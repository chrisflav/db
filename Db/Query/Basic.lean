/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Std
import Db.Utils.VarChar
import Db.Utils.FromString
import Db.Utils.Float
import Db.Utils.Enum
import Db.Utils.String

class Indexing (α : Type) : Type extends Enum α, Hashable α where
  [decidableEq : DecidableEq α]
  [toString : ToString α]
  [fromString : FromString α]
  fromString_toString (x : α) : FromString.fromString (ToString.toString x) = some x := by
    intro x; induction x <;> rfl

attribute [reducible, instance] Indexing.toString Indexing.fromString Indexing.decidableEq
attribute [simp, grind .] Indexing.fromString_toString

theorem Indexing.injective_toString {α : Type} [Indexing α] :
    Function.Injective (ToString.toString (α := α)) := by
  intro a b h
  rw [← Option.some_inj, ← Indexing.fromString_toString, ← Indexing.fromString_toString, h]

structure IUnit (name : String) : Type where
  deriving DecidableEq, Hashable

instance (name : String) : Indexing (IUnit name) where
  toString.toString _ := name
  fromString.fromString s := if s == name then some ⟨⟩ else none
  fromString_toString := by simp
  length := 1
  encoding.toFun _ := 0
  encoding.invFun _ := ⟨⟩
  encoding.invFun_toFun := by grind
  encoding.toFun_invFun := by grind

class Disjoint (α β : Type) [Indexing α] [Indexing β] : Prop where
  ne_toString (a : α) (b : β) : toString a ≠ toString b
  fromString_eq_none_left (a : α) : (FromString.fromString (toString a) : Option β) = none
  fromString_eq_none_right (b : β) : (FromString.fromString (toString b) : Option α) = none

@[reducible] def Indexing.sumOfDisjoint (α β : Type) [Indexing α] [Indexing β] [Disjoint α β] :
    Indexing (α ⊕ β) where
  length := Enum.length α + Enum.length β
  encoding :=
    (Db.Equiv.sumCongr Enum.encoding Enum.encoding).trans Db.finSumFinEquiv
  toString.toString := Sum.elim ToString.toString ToString.toString
  fromString.fromString s :=
    match (FromString.fromString s : Option α) with
    | some x => some (.inl x)
    | none => FromString.fromString s >>= fun b ↦ some (.inr b)
  hash :=
    -- this is probably bad?
    Sum.elim hash hash
  fromString_toString x := by
    obtain (a | b) := x
    · simp
    · simp [Disjoint.fromString_eq_none_right]

@[reducible] def Indexing.sum (α β : Type) [Indexing α] [Indexing β] : Indexing (α ⊕ β) where
  length := Enum.length α + Enum.length β
  encoding :=
    (Db.Equiv.sumCongr Enum.encoding Enum.encoding).trans Db.finSumFinEquiv
  toString.toString :=
    Sum.elim (fun a => s!"left__{ToString.toString a}")
      (fun a => s!"right__{ToString.toString a}")
  fromString.fromString s := do
    if let some suffix := s.stripPrefix? "left__" then
      let a : α ← FromString.fromString suffix
      return .inl a
    else if let some suffix := s.stripPrefix? "right__" then
      let a : β ← FromString.fromString suffix
      return .inr a
    else
      none
  hash :=
    -- this is probably bad?
    Sum.elim hash hash
  fromString_toString x := by
    obtain (a | b) := x
    · simp [Indexing.fromString_toString]
    · have hne : ∀ r : String, "right__" ++ ToString.toString b ≠ "left__" ++ r := by
        intro r h
        have hl := congrArg String.toList h
        rw [String.toList_append, String.toList_append] at hl
        simp only [show "right__".toList = ['r', 'i', 'g', 'h', 't', '_', '_'] from by decide,
          show "left__".toList = ['l', 'e', 'f', 't', '_', '_'] from by decide] at hl
        simp at hl
      simp [String.stripPrefix?_eq_none hne, Indexing.fromString_toString]

inductive DBType where
  | bool : DBType
  | int : DBType
  | varchar (n : Nat) : DBType
  /-- Character data of unbounded length. -/
  | text : DBType
  /-- Binary floating point at double precision — an IEEE 754 `binary64`, which is Lean's `Float`.
  `REAL` to SQLite, `double precision` to PostgreSQL. -/
  | float : DBType
  deriving BEq, Repr, DecidableEq, Hashable

protected abbrev DBType.Value : DBType → Type
  | .bool => Bool
  | .varchar n => VarChar n
  | .text => String
  | .int => Int
  | .float => Float

instance (t : DBType) : ToString t.Value where
  toString x :=
    match t with
    | .bool => toString x
    | .varchar _ => toString x
    | .text => x
    | .int => toString x
    -- Seventeen significant digits rather than the six `Float.toString` prints: a value printed
    -- here is one someone may read back.
    | .float => Float.toDecimalString x

instance (t : DBType) : Inhabited t.Value where
  default :=
    match t with
    | .bool => default
    | .varchar _ => ⟨"", by simp⟩
    | .text => default
    | .int => default
    | .float => default

instance : (t : DBType) → FromString t.Value
  | .bool => inferInstance
  | .int => inferInstance
  | .varchar _ => inferInstance
  | .text => inferInstance
  | .float => inferInstance

/-- The value a column takes when an insert does not supply one. -/
inductive ColumnDefault where
  | int (n : Int)
  | str (s : String)
  | bool (b : Bool)
  | null
  /-- A call the database evaluates when a row is inserted, given as the SQL text of the call,
  e.g. `"unixepoch()"`. -/
  | call (fn : String)
  deriving Repr, BEq, DecidableEq, Hashable

structure Column where
  type : DBType
  nullable : Bool
  /-- The value the database fills in when an insert omits this column. -/
  default? : Option ColumnDefault := none
  /-- Whether the database generates this column's value when an insert omits it. Both backends
  only support this for a single-column integer primary key. -/
  autoIncrement : Bool := false
  deriving Repr, Hashable, DecidableEq

/--
Equality of columns as the migration machinery compares them.

The databases rewrite the text of an expression default when they report it back — PostgreSQL
reports a declared `abs(-1)` as `abs('-1'::integer)` — so two expression defaults cannot be
compared by their text and are treated as the same. The consequence is that a change to an
expression default is not migrated; the alternative would be an `autoUpdate` that never reaches a
fixed point.
-/
instance : BEq Column where
  beq c₁ c₂ :=
    c₁.type == c₂.type && c₁.nullable == c₂.nullable && c₁.autoIncrement == c₂.autoIncrement &&
      match c₁.default?, c₂.default? with
      | some (.call _), some (.call _) => true
      -- A column with no default already defaults to `NULL`, so `DEFAULT NULL` declares nothing.
      -- PostgreSQL discards it outright for most types, so the two have to compare equal.
      | some .null, none => true
      | none, some .null => true
      | d₁, d₂ => d₁ == d₂

/-- Whether an insert may leave this column out, because the database can supply a value for it:
its declared default, a generated one, or `NULL`.

A `DEFAULT NULL` supplies nothing a `NOT NULL` column could use, so it does not make one
omittable. -/
def Column.isOptional (c : Column) : Bool :=
  c.nullable || c.autoIncrement ||
    match c.default? with
    | some .null => false
    | some _ => true
    | none => false

abbrev Column.Value : Column → Type
  | { type := type, nullable := false, .. } => type.Value
  | { type := type, nullable := true, .. } => Option type.Value

instance : (col : Column) → Inhabited col.Value
  | { type := _, nullable := false, .. } => inferInstance
  | { type := _, nullable := true, .. } => inferInstance

instance : (col : Column) → ToString col.Value
  | { type := _, nullable := false, .. } => inferInstance
  | { type := _, nullable := true, .. } => inferInstance

/-- Decode the value a backend read for this column, where `none` is SQL's `NULL`.

Reading `NULL` out of a column not declared nullable fails rather than being confused with the
empty string, which for a `text` column is an ordinary value. -/
def Column.ofRawValue? : (col : Column) → Option String → Option col.Value
  | { type := _, nullable := false, .. }, none => none
  | { type := _, nullable := false, .. }, some s => FromString.fromString s
  | { type := _, nullable := true, .. }, none => some none
  | { type := type, nullable := true, .. }, some s => do
    let val : type.Value ← FromString.fromString s
    return some val

example : (Column.mk .int false none false).Value = Int := rfl

/-- What happens to a row referencing a row that is deleted, or whose referenced columns are
updated. -/
inductive ForeignKeyAction where
  | noAction
  | restrict
  | cascade
  | setNull
  | setDefault
  deriving Repr, BEq, DecidableEq, Hashable

/--
A foreign key of a table whose columns are indexed by `Index`: some of its columns reference
columns of another table.

The referenced table and its columns are named by strings, since a `Table` does not know the
database it belongs to.
-/
structure ForeignKey (Index : Type) where
  /-- The referencing columns of this table. -/
  columns : List Index
  /-- The name of the referenced table. -/
  foreignTable : String
  /-- The names of the referenced columns, in the order matching `columns`. -/
  foreignColumns : List String
  onDelete : ForeignKeyAction := .noAction
  onUpdate : ForeignKeyAction := .noAction
  deriving Repr, BEq, DecidableEq, Hashable

/-- The SQL spelling of a referential action. -/
def ForeignKeyAction.sql : ForeignKeyAction → String
  | .noAction => "NO ACTION"
  | .restrict => "RESTRICT"
  | .cascade => "CASCADE"
  | .setNull => "SET NULL"
  | .setDefault => "SET DEFAULT"

/-- Rename the columns of a foreign key along `f`. -/
def ForeignKey.map {α β : Type} (f : α → β) (fk : ForeignKey α) : ForeignKey β where
  columns := fk.columns.map f
  foreignTable := fk.foreignTable
  foreignColumns := fk.foreignColumns
  onDelete := fk.onDelete
  onUpdate := fk.onUpdate

/-- The direction of one `ORDER BY` key. -/
inductive SortDirection where
  | asc
  | desc
  deriving DecidableEq, Repr, BEq, Hashable

/-- How character data is compared when it is ordered or indexed.

`binary` compares by code point, which is what both backends do unasked. `caseInsensitive` is
named here rather than spelled, because the two backends spell it differently: SQLite has a
`NOCASE` collation, PostgreSQL has no case-insensitive collation by default and gets `lower(...)`
around the value instead. Naming it keeps an `ORDER BY` and the index meant to serve it written the
same way, which is the only way the index is any use. -/
inductive Collation where
  | binary
  | caseInsensitive
  deriving DecidableEq, Repr, BEq, Hashable

/-- Where `NULL`s sort relative to ordinary values.

`default` leaves it to the database, which does not agree with itself across directions, let alone
across backends: SQLite and PostgreSQL both sort `NULL`s first ascending and last descending, so a
query that wants them consistently at one end has to say so. -/
inductive NullsOrder where
  | «default»
  | first
  | last
  deriving DecidableEq, Repr, BEq, Hashable

/-- One key of an index: a column of the table, the direction it is stored in, and the collation it
is compared under.

The same three fields as a `SortKey`, and for the same reason: an index is only of use to an
`ORDER BY` that asks for the order the index is in. -/
structure IndexKey (Index : Type) where
  column : Index
  direction : SortDirection := .asc
  collation : Collation := .binary
  deriving Repr, BEq, DecidableEq, Hashable

/-- An index on a table: a name, the keys it is ordered by, and whether it constrains those keys to
be unique.

The name is given rather than derived because it is what `DROP INDEX` takes, and because both
backends require it to be unique across the whole database rather than within the table. -/
structure TableIndex (Index : Type) where
  name : String
  keys : List (IndexKey Index)
  unique : Bool := false
  deriving Repr, BEq, DecidableEq, Hashable

/-- Rename the columns of an index key along `f`. -/
def IndexKey.map {α β : Type} (f : α → β) (k : IndexKey α) : IndexKey β where
  column := f k.column
  direction := k.direction
  collation := k.collation

/-- Rename the columns of an index along `f`. -/
def TableIndex.map {α β : Type} (f : α → β) (i : TableIndex α) : TableIndex β where
  name := i.name
  keys := i.keys.map (IndexKey.map f)
  unique := i.unique

structure Table where
  Index : Type
  [indexing : Indexing Index]
  columns : Index → Column
  /-- The columns of the primary key, in order. Empty for a table without one. -/
  primaryKey : List Index := []
  /-- The groups of columns that have to be unique together. -/
  unique : List (List Index) := []
  /-- The foreign keys of the table. -/
  foreignKeys : List (ForeignKey Index) := []
  /-- The indexes of the table.

  Unlike the constraints above, a change to these *is* migrated: `CREATE INDEX` and `DROP INDEX`
  say the whole change, where a constraint change would mean rebuilding the table. -/
  indexes : List (TableIndex Index) := []

attribute [instance] Table.indexing

@[ext]
structure Table.Entry (table : Table) : Type where
  value (idx : table.Index) : (table.columns idx).Value

structure Database where
  Index : Type
  [indexing : Indexing Index]
  tables : Index → Table

attribute [instance] Database.indexing

--@[grind]
--def Table.HasColumn (t : Table) (name : String) : Prop :=
--  name ∈ t.columns

structure Database.Ident (d : Database) where
  tableName : d.Index
  columnName : (d.tables tableName).Index
  column : Column := (d.tables tableName).columns columnName
  column_eq : (d.tables tableName).columns columnName = column := by grind
  deriving DecidableEq, Hashable

def Database.Ident.table {d : Database} (i : d.Ident) : Table :=
  d.tables i.tableName

def Database.Ident.dbtype {d : Database} (i : d.Ident) : DBType :=
  i.column.type

def Database.Ident.toString {d : Database} (i : d.Ident) : String :=
  s!"{i.tableName}__{i.columnName}"

def Database.Ident.all (d : Database) : Array d.Ident := Id.run do
  let mut res := #[]
  for table in Enum.all d.Index do
    for column in Enum.all (d.tables table).Index do
      res := res.push { tableName := table
                        columnName := column }
  return res

inductive Database.Name (d : Database) where
  | ident (i : d.Ident) : Name d
  /-- A value a query computes rather than reads from a table, such as an aggregate. It carries a
  full `Column` rather than a `DBType`, because such a value can be `NULL` even when no column it
  is computed from is nullable. -/
  | computation (n : String) (c : Column) : Name d
  deriving DecidableEq, Hashable

structure View (d : Database) where
  Index : Type
  [indexing : Indexing Index]
  name : Index → d.Name

attribute [instance] View.indexing

def View.prod {d : Database} (view₁ view₂ : View d) : View d where
  Index := view₁.Index ⊕ view₂.Index
  indexing := .sum _ _
  name := Sum.elim view₁.name view₂.name

structure View.Hom {d : Database} (view₁ view₂ : View d) where
  map : view₁.Index → view₂.Index
  name_map (idx : view₁.Index) : view₂.name (map idx) = view₁.name idx

attribute [simp] View.Hom.name_map

def View.Hom.id {d : Database} (view : View d) : Hom view view where
  map i := i
  name_map _ := rfl

def View.Hom.comp {d : Database} {view₁ view₂ view₃ : View d} (f : view₁.Hom view₂)
    (g : view₂.Hom view₃) : Hom view₁ view₃ where
  map := g.map ∘ f.map
  name_map _ := by simp

/-- The `View.Hom` given by `map`, with the obligation that it preserves names discharged by
splitting the index into cases and checking each by `rfl`.

Writing a `Query.project` by hand means writing such a `Hom`, and its obligation is invariably
true by computation: both sides are the very same `Database.Name`, reached through two different
index types. Spelling `name_map` out at every use site is boilerplate that says nothing, and the
`by intro i; cases i <;> rfl` it amounts to is easy to get subtly wrong when the index is a nested
sum. An index that needs more than one split — `(a ⊕ b) ⊕ c` — is handled by passing the proof
explicitly, e.g. `by rintro ((_ | _) | _) <;> rfl`. -/
def View.Hom.ofMap {d : Database} {view₁ view₂ : View d} (map : view₁.Index → view₂.Index)
    (name_map : ∀ idx, view₂.name (map idx) = view₁.name idx := by intro i; cases i <;> rfl) :
    view₁.Hom view₂ where
  map := map
  name_map := name_map

def View.sumInl {d : Database} (view₁ view₂ : View d) : Hom view₁ (view₁.prod view₂) where
  map := Sum.inl
  name_map _ := rfl

def View.sumInr {d : Database} (view₁ view₂ : View d) : Hom view₂ (view₁.prod view₂) where
  map := Sum.inr
  name_map _ := rfl

def Database.Name.column {d : Database} : d.Name → Column
  | .ident i => i.column
  | .computation _ c => c

def Database.Name.dbtype {d : Database} : d.Name → DBType
  | .ident i => i.dbtype
  | .computation _ c => c.type

def Database.Name.toString {d : Database} : d.Name → String
  | .ident i => i.toString
  | .computation s _ => s

/-- The same view with every column nullable.

This is what an outer join does to the side that may not match: a row of the left-hand query that
finds no partner still comes back, with `NULL` in every column of the right. The columns become
`computation` names rather than staying `ident`s, a nullable column of a table being a different
column from the one the table declares — the name and the type they carry are unchanged, so an
expression over the view and the aliases the SQL uses are the same either way. -/
def View.nullable {d : Database} (view : View d) : View d where
  Index := view.Index
  indexing := view.indexing
  name i := .computation (view.name i).toString { (view.name i).column with nullable := true }

/-- The name a view gives one of its columns, which is the alias the generated SQL uses for it.

A function rather than `toString` written at the use site: `(v₁.prod v₂).Index` unfolds to a `Sum`,
and instance resolution then finds the derived `ToString` for sums rather than the one the view's
own `Indexing` provides, which is the one that says `left__`/`right__`. Taking the view as a
parameter keeps its index type abstract, so the right instance is the only one there is. -/
def View.alias {d : Database} (view : View d) (i : view.Index) : String :=
  ToString.toString i

/-- The one-column view holding a computed value under the name `name`. -/
def View.singleton (d : Database) (name : String) (c : Column) : View d where
  Index := IUnit name
  name _ := .computation name c

@[ext]
structure View.Entry {d : Database} (view : View d) : Type where
  value (idx : view.Index) : (view.name idx).column.Value

def Table.names {d : Database} (tname : d.Index) :
    Std.HashSet d.Name :=
  .ofList ((Enum.all (d.tables tname).Index).toList.map
    fun i ↦ .ident ⟨tname, i, (d.tables tname).columns i, rfl⟩)

def Table.view {d : Database} (tableName : d.Index) : View d where
  Index := (d.tables tableName).Index
  name colName := .ident { tableName := tableName
                           columnName := colName }

-- TODO: add simp lemmas
def Table.entryViewEquiv {d : Database} (tableName : d.Index) :
    (Table.view tableName).Entry ≃ (d.tables tableName).Entry where
  toFun e := { value idx := e.value idx }
  invFun e := { value idx := e.value idx }

/-- Whether values of a type are character data, and hence comparable with SQL's `LIKE`. -/
def DBType.isTextLike : DBType → Bool
  | .varchar _ => true
  | .text => true
  | _ => false

/-- One `ORDER BY` key: a column of the view, the direction to sort it in, the collation to compare
it under, and where its `NULL`s go.

Sorting is by column rather than by arbitrary expression; that is what the backends need and it
keeps the key independent of `DBExpr`. The collation and the null placement are modifiers of the
key rather than expressions over it for the same reason, and because an index can be declared to
match them — see `TableIndex`. -/
structure SortKey {d : Database} (view : View d) where
  column : view.Index
  direction : SortDirection := .asc
  collation : Collation := .binary
  nulls : NullsOrder := .default

/-- An aggregate function of one column. -/
inductive AggregateFn where
  | count
  | countDistinct
  | sum
  | min
  | max
  /-- The arithmetic mean. Its result is a `float` whatever it is applied to, an average being a
  value the column's own type generally has no room for. -/
  | avg
  deriving DecidableEq, Repr

/-- The name under which an aggregate function is applied in SQL. -/
def AggregateFn.toString : AggregateFn → String
  | .count | .countDistinct => "COUNT"
  | .sum => "SUM"
  | .min => "MIN"
  | .max => "MAX"
  | .avg => "AVG"

/-- Whether the aggregate applies to the distinct values of its column. -/
def AggregateFn.distinct : AggregateFn → Bool
  | .countDistinct => true
  | _ => false

/-- Whether the function is defined on values of this type. Counting works on anything, `SUM` and
`AVG` only on numbers, and `MIN`/`MAX` on everything the databases order, which excludes
booleans. -/
def AggregateFn.appliesTo : AggregateFn → DBType → Bool
  | .count, _ => true
  | .countDistinct, _ => true
  | .sum, t => t == .int || t == .float
  | .avg, t => t == .int || t == .float
  | .min, t => t != .bool
  | .max, t => t != .bool

/-- How one output column of an aggregate query is computed from the columns of its source. -/
inductive AggregateEntry {d : Database} (source : View d) : Type where
  /-- A column that is grouped over. It is selected as is and appears in `GROUP BY`. -/
  | group (col : source.Index)
  /-- `COUNT(*)`, the number of rows in the group. -/
  | countAll
  /-- An aggregate function applied to one column, which has to be defined on that column's
  type. -/
  | apply (f : AggregateFn) (col : source.Index)
      (h : f.appliesTo (source.name col).dbtype := by rfl)

/-- The column an entry computes, including whether its value can be `NULL`. -/
def AggregateEntry.column {d : Database} {source : View d} : AggregateEntry source → Column
  | .group col => (source.name col).column
  | .countAll => { type := .int, nullable := false }
  | .apply .count _ _ => { type := .int, nullable := false }
  | .apply .countDistinct _ _ => { type := .int, nullable := false }
  -- An average is not a value of the column's own type: the mean of an `int` column is not an
  -- integer, and both backends hand one back as a floating-point number.
  | .apply .avg _ _ => { type := .float, nullable := true }
  -- `SUM`, `MIN` and `MAX` are `NULL` for a group in which every value is `NULL`, whatever the
  -- column they are applied to.
  | .apply _ col _ => { type := (source.name col).dbtype, nullable := true }

/-- The columns of `source` that an aggregation groups over, i.e. those its output selects
unaggregated. -/
def AggregateEntry.groupColumn {d : Database} {source : View d} :
    AggregateEntry source → Option source.Index
  | .group col => some col
  | _ => none

/--
An aggregation of the rows of `source` into the columns of `out`: every column of `out` is either
one of the columns of `source` that is grouped over, or an aggregate function of the rows of a
group.

The `out` view is supplied by the caller, which is what keeps this general: its columns are
typically `Database.Name.computation` names, whose type has to agree with what the corresponding
entry computes.
-/
structure Aggregation {d : Database} (source out : View d) where
  /-- What each output column is computed from. -/
  entry : out.Index → AggregateEntry source
  /-- Each output column is declared exactly as its entry computes it. This is an equality of
  `Column`s rather than of `DBType`s: getting the nullability wrong would make the backend read a
  `NULL` into a type that has no value for it. -/
  column_entry : ∀ i, (entry i).column = (out.name i).column := by
    intro i; first | rfl | (cases i <;> rfl)

/-- The columns that are grouped over, in the order of the output view. -/
def Aggregation.groupColumns {d : Database} {source out : View d} (a : Aggregation source out) :
    List source.Index :=
  (Enum.all out.Index).toList.filterMap fun i => (a.entry i).groupColumn

mutual

/--
A typed expression over the columns of `view`.

A `DBExpr` is pure syntax: it carries no semantics of its own and is translated to SQL by the
backends. In particular SQL's three-valued logic is not modelled here; `NULL` propagates through
the comparisons exactly as the target database defines it, which is why `isNull` rather than
`eq _ (null _)` is the way to test for `NULL`.
-/
inductive DBExpr (d : Database) : View d → DBType → Type 1 where
  /-- The literal `TRUE`. -/
  | true {view : View d} : DBExpr d view .bool
  /-- The literal `FALSE`. -/
  | false {view : View d} : DBExpr d view .bool
  /-- Conjunction, `AND`. -/
  | and {view : View d} (e₁ e₂ : DBExpr d view .bool) : DBExpr d view .bool
  /-- Disjunction, `OR`. -/
  | or {view : View d} (e₁ e₂ : DBExpr d view .bool) : DBExpr d view .bool
  /-- Negation, `NOT`. -/
  | not {view : View d} (e : DBExpr d view .bool) : DBExpr d view .bool
  /-- Equality, `=`. -/
  | eq {view : View d} {t : DBType} (e₁ e₂ : DBExpr d view t) : DBExpr d view .bool
  /-- Disequality, `<>`. -/
  | ne {view : View d} {t : DBType} (e₁ e₂ : DBExpr d view t) : DBExpr d view .bool
  /-- Strictly less than, `<`. -/
  | lt {view : View d} {t : DBType} (e₁ e₂ : DBExpr d view t) : DBExpr d view .bool
  /-- Less than or equal, `<=`. -/
  | le {view : View d} {t : DBType} (e₁ e₂ : DBExpr d view t) : DBExpr d view .bool
  /-- Strictly greater than, `>`. -/
  | gt {view : View d} {t : DBType} (e₁ e₂ : DBExpr d view t) : DBExpr d view .bool
  /-- Greater than or equal, `>=`. -/
  | ge {view : View d} {t : DBType} (e₁ e₂ : DBExpr d view t) : DBExpr d view .bool
  /-- `IS NULL`. -/
  | isNull {view : View d} {t : DBType} (e : DBExpr d view t) : DBExpr d view .bool
  /-- `IS NOT NULL`. -/
  | isNotNull {view : View d} {t : DBType} (e : DBExpr d view t) : DBExpr d view .bool
  /-- Pattern match, `LIKE`. In the pattern, `%` and `_` are wildcards and `\` escapes the
  character after it, including itself; a literal backslash is therefore written `\\`. This is
  declared to the backend as `ESCAPE '\'`, since PostgreSQL and SQLite disagree on the default.
  `DBExpr.likeEscape` escapes a string to be matched literally. -/
  | like {view : View d} {t : DBType} (e : DBExpr d view t) (pattern : String)
      (h : t.isTextLike := by rfl) : DBExpr d view .bool
  /-- Membership in a literal list of values, `IN (v₁, ..., vₙ)`. An empty list is `FALSE`. -/
  | inList {view : View d} {t : DBType} (e : DBExpr d view t) (values : List t.Value) :
      DBExpr d view .bool
  /-- Membership in the `col` column of a subquery, `IN (SELECT col FROM ...)`. The column has to
  have the same type as `e`, which for a literal index is checked by the default `rfl`. -/
  | inSubquery {view sub : View d} {t : DBType} (e : DBExpr d view t) (q : Query d sub)
      (col : sub.Index) (h : (sub.name col).dbtype = t := by rfl) : DBExpr d view .bool
  /-- The column named by `i`. Its `DBType` has to be the one the view assigns to `i`, which for a
  literal index is checked by the default `rfl`. -/
  | var {view : View d} (i : view.Index) (t : DBType)
      (h : (view.name i).dbtype = t := by rfl) : DBExpr d view t
  /-- Addition. Only on integers, `DBType` having no other numeric type. -/
  | add {view : View d} (e₁ e₂ : DBExpr d view .int) : DBExpr d view .int
  /-- Subtraction. -/
  | sub {view : View d} (e₁ e₂ : DBExpr d view .int) : DBExpr d view .int
  /-- Multiplication. -/
  | mul {view : View d} (e₁ e₂ : DBExpr d view .int) : DBExpr d view .int
  /-- A string literal. -/
  | str {view : View d} {n : Nat} (s : VarChar n) : DBExpr d view (.varchar n)
  /-- A string literal at type `text`. `str` is the bounded one, at `varchar n`; a comparison
  has both operands at one type, so a `text` column needs a literal at its own. -/
  | text {view : View d} (s : String) : DBExpr d view .text
  /-- An integer literal. -/
  | int {view : View d} (n : Int) : DBExpr d view .int
  /-- A floating-point literal. It is rendered at seventeen significant digits of the exact binary
  value, so that the database stores the value that was written rather than a rounding of it. NaN
  and the infinities have no such literal, and a statement carrying one is refused by the backend
  before it is run rather than rendered into SQL no database will parse. -/
  | float {view : View d} (x : Float) : DBExpr d view .float
  /-- The literal `NULL`, at a given type. -/
  | null {view : View d} (t : DBType) : DBExpr d view t

/--
A query on the database `d` indexed over the (unique) names of the outputs.
-/
inductive Query (d : Database) : View d → Type 1 where
  /-- All rows of a table. -/
  | all (table : d.Index) : Query d (Table.view table)
  /-- Filter a query by a condition. -/
  | filter {view : View d} (e : DBExpr d view .bool) (q : Query d view) : Query d view
  /--
  Cross join (cartesian product). All other join operations can be obtained combining this
  with the appropriate filter condition.
  -/
  | join {s t : View d} (q₁ : Query d s) (q₂ : Query d t) : Query d (s.prod t)
  /--
  Left outer join: every row of `q₁`, paired with the rows of `q₂` the condition matches, and with
  `NULL` throughout the right-hand columns where it matches none.

  Unlike `join` this carries its condition, rather than being filtered afterwards: a `WHERE` runs
  after the join has already decided which rows found no partner, so filtering a cross product
  cannot express an outer join however the condition is written.

  The result view has the right-hand side nullable, which is what the join does to it.
  -/
  | leftJoin {s t : View d} (q₁ : Query d s) (q₂ : Query d t)
      (on : DBExpr d (s.prod t.nullable) .bool) : Query d (s.prod t.nullable)
  -- Example: `Query d (s.prod t) -> Query d s`
  | project {s t : View d} (p : t.Hom s) (q₁ : Query d s) : Query d t
  /-- Sort the rows of a query. Sorting is view-preserving: the output columns are unchanged. -/
  | orderBy {view : View d} (keys : List (SortKey view)) (q : Query d view) : Query d view
  /-- Keep at most `n` rows. -/
  | limit {view : View d} (n : Nat) (q : Query d view) : Query d view
  /-- Skip the first `n` rows. -/
  | offset {view : View d} (n : Nat) (q : Query d view) : Query d view
  /-- Group the rows of `q` and aggregate each group into a row of `out`. -/
  | aggregate {source out : View d} (a : Aggregation source out) (q : Query d source) : Query d out
  /--
  Extend every row of `q` with a column computed from that row.

  This is what a `SELECT` list does beyond naming columns: `project` renames and drops them, and
  `aggregate` computes over a group, but neither computes a value from the row in front of it.
  -/
  | extend {view : View d} (name : String) (c : Column) (e : DBExpr d view c.type)
      (q : Query d view) : Query d (view.prod (View.singleton d name c))
  /--
  Extend every row of `q` with one value computed by a subquery over `sub`, correlated with that
  row: `on` is a condition over the outer row and the inner one together, and `agg` says what to
  compute over the inner rows it selects.

  This is the `(SELECT COUNT(*) FROM child WHERE child.parent = parent.id)` of a `SELECT` list,
  which no combination of the other constructors expresses: a join would multiply the outer rows by
  the inner ones rather than reducing them, and an aggregate over a join would lose the outer rows
  that match nothing.

  `agg` may not be a `group`, which would make the subquery return one row per group rather than
  the single value a `SELECT` list has room for.
  -/
  | correlate {outer inner : View d} (name : String) (q : Query d outer) (sub : Query d inner)
      (on : DBExpr d (outer.prod inner) .bool) (agg : AggregateEntry inner)
      (h : agg.groupColumn.isNone = true := by rfl) :
      Query d (outer.prod (View.singleton d name agg.column))
  /--
  The rows of the recursive relation `name`: usable only inside the `step` of a
  `Query.recursive name`, where it stands for the rows found so far.

  Nothing in the types ties the two together. `Query` is an inductive and cannot bind a variable,
  so the reference is by name, and a `cteRef` outside its `recursive` renders SQL naming a relation
  that does not exist. The alternative — a higher-order `recursive` taking its step as a function of
  a query — would tie them, at the price of `Query` no longer being an ordinary inductive, which is
  what everything traversing one relies on.
  -/
  | cteRef (name : String) (view : View d) : Query d view
  /--
  A recursive common table expression: the rows of `base`, then repeatedly the rows of `step`
  computed over the rows found so far — which `step` reaches through `cteRef name view` — until a
  step finds nothing new.

  `base` and `step` produce the same view: the CTE has one column list, and the `UNION ALL` that
  joins the two matches its operands by position. `UNION ALL` and not `UNION`: a row reached twice
  is returned twice, so a `step` over a graph that may contain a cycle has to bound itself,
  typically by carrying a depth column and comparing it with `DBExpr.lt` — see the README.
  Deduplicating with `UNION` instead would cut the simplest cycles only, not one whose rows differ
  in a column such as that depth, and it would silently drop rows the user asked for; a bound the
  step states is the honest version.

  The name is what the reader of the generated SQL sees, so it is taken as given rather than made
  unique: two `recursive` queries with the same name in one statement declare the same CTE twice,
  and the database rejects the statement. Names have to be unique per statement.
  -/
  | recursive {view : View d} (name : String) (base : Query d view) (step : Query d view) :
      Query d view

end

/-- Escape the SQL `LIKE` wildcards `%` and `_` in `s`, as well as the escape character `\`
itself, so that a pattern built from it matches `s` literally. -/
def DBExpr.likeEscape (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "%" "\\%" |>.replace "_" "\\_"

/-- `e LIKE '%s%'`, matching rows in which `s` occurs as a substring. -/
def DBExpr.contains {d : Database} {view : View d} {t : DBType} (e : DBExpr d view t) (s : String)
    (h : t.isTextLike := by rfl) : DBExpr d view .bool :=
  .like e s!"%{DBExpr.likeEscape s}%" h

-- The `isTextLike` side condition has to be dischargeable when the length of the column is not a
-- literal, so that helpers over `like` can be length-polymorphic.
example {d : Database} {n : Nat} {view : View d} (e : DBExpr d view (.varchar n)) :
    DBExpr d view .bool :=
  .like e "abc%"

example {d : Database} {n : Nat} {view : View d} (e : DBExpr d view (.varchar n)) :
    DBExpr d view .bool :=
  .contains e "abc"

/-- `SELECT COUNT(*)`: the number of rows of `q`, as a query with a single `int` column named
`name`. -/
def Query.countAll {d : Database} {view : View d} (q : Query d view) (name : String := "count") :
    Query d (View.singleton d name { type := .int, nullable := false }) :=
  .aggregate { entry _ := .countAll } q

/-- The single value of a row of a query over `View.singleton`. -/
def View.singletonValue {d : Database} {name : String} {c : Column}
    (e : (View.singleton d name c).Entry) : c.Value :=
  e.value ⟨⟩

def signature {d : Database} (s : Std.HashSet d.Name) : Std.HashMap d.Name DBType :=
  s.inner.map (fun n _ ↦ n.dbtype)

/-- What an insert does with a row it cannot store because storing it would violate a uniqueness
constraint — a primary key, a `UNIQUE` group, or a unique index.

`update` is an upsert, and sets the named columns to the values the insert was carrying, which is
what `excluded` refers to in SQL. Both backends require a conflict target for it: they will not
guess which constraint an update is meant to resolve. -/
inductive Database.ConflictAction (d : Database) (tableName : d.Index) where
  /-- Fail, which is what an insert does unasked. -/
  | error
  /-- Skip the row and carry on, leaving the row already there as it is. -/
  | ignore
  /-- Overwrite `set` on the row already there with the values this insert carried, when the row
  conflicts on `target`. -/
  | update (target : List (d.tables tableName).Index) (set : List (d.tables tableName).Index)

/--
The data of a row to insert into `tableName`: a value for each column, except for those the
database can supply a value for itself.
-/
structure Database.Insert (d : Database) (tableName : d.Index) where
  /-- The value to insert into each column, `none` to leave it to the database. -/
  value (idx : (d.tables tableName).Index) : Option ((d.tables tableName).columns idx).Value
  /-- What to do with a row that conflicts with one already stored. -/
  onConflict : Database.ConflictAction d tableName := .error
  /-- A column may only be left out if the database has a value for it, i.e. if it has a default
  or is nullable. -/
  omitted_isOptional :
      -- Over the list rather than the array: `Array.all` does not reduce in the kernel, so the
      -- side condition could then only be discharged by `native_decide`.
      (Enum.all (d.tables tableName).Index).toList.all
        (fun idx => (value idx).isSome || ((d.tables tableName).columns idx).isOptional) := by
    first | rfl | decide

/--
An update of the rows of `tableName` that satisfy `condition`: every column is either set to the
value of an expression over the row being updated, or left alone.
-/
structure Database.Update (d : Database) (tableName : d.Index) where
  /-- The new value of each column, `none` to leave it alone. A nullable column is set to `NULL`
  with `DBExpr.null`. -/
  value (idx : (d.tables tableName).Index) :
    Option (DBExpr d (Table.view tableName) ((d.tables tableName).columns idx).type)
  /-- The rows to update. The default updates every row of the table. -/
  condition : DBExpr d (Table.view tableName) .bool := .true

/--
A deletion of the rows of `tableName` that satisfy `condition`.

Like `Database.Update`, this names the table it acts on rather than deriving it from the columns
the condition happens to mention: SQL deletes from one table, and a condition over a join view
mentions columns that are only in scope inside a subquery.
-/
structure Database.Delete (d : Database) (tableName : d.Index) where
  /-- The rows to delete. The default deletes every row of the table. -/
  condition : DBExpr d (Table.view tableName) .bool := .true

/-- The update that sets no column at all, which leaves every row unchanged. -/
def Database.Update.nothing {d : Database} {tableName : d.Index} : d.Update tableName where
  value _ := none

/-- The insert that supplies a value for every column of the table the database does not generate
itself. The value an entry holds for an auto-incrementing column is meaningless before the row
exists, so it is left out and the database assigns one. -/
def Database.Insert.ofEntry {d : Database} {tableName : d.Index}
    (e : (d.tables tableName).Entry) : d.Insert tableName where
  value idx :=
    if ((d.tables tableName).columns idx).autoIncrement then none else some (e.value idx)
  omitted_isOptional := by
    simp only [List.all_eq_true]
    intro i _
    by_cases h : ((d.tables tableName).columns i).autoIncrement <;>
      simp [h, Column.isOptional]

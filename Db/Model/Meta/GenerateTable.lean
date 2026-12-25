/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Lean.Elab.Tactic.Meta
import Lean.Elab.Command
import Lean.Elab.Deriving.Basic
import Lean.Meta.Constructions.CtorIdx
import Lean.Meta.Constructions.CasesOn
import Db.Query.Basic
import Db.Utils.Equiv
import Db.Migration.Basic
import Db.Model.HasTable
import Db.Utils.FinCases

universe u

open Lean Elab Command

syntax (name := generateTableStx) "generate_table " ident : command

def mkEnumDeclaration (name : Name) (names : List Name) : Declaration :=
  Lean.mkInductiveDeclEs [] 0 [
    { name := name
      type := .sort 1
      ctors := names.map fun arg ↦ { name := name ++ arg, type := .const name [] } }
  ] false

def fromEnumWithoutMotive (name : Name) (expr : Array Expr) : MetaM Expr := do
  Meta.withLocalDecl `x BinderInfo.default (.const name []) fun x => do
    let body ← Meta.mkAppOptM (name ++ `casesOn) (#[none, some x] ++ (expr.map Option.some))
    Meta.mkLambdaFVars #[x] body

def fromDepEnum (name : Name) (expr : Array (Expr × Expr)) : MetaM Expr := do
  let motive : Expr ← fromEnum name (expr.map Prod.snd) (.sort 1)
  Meta.withLocalDecl `x BinderInfo.default (.const name []) fun x => do
    let body ← Meta.mkAppOptM (name ++ `casesOn)
      (#[some motive, some x] ++ (expr.map (Option.some ∘ Prod.fst)))
    Meta.mkLambdaFVars #[x] body

@[reducible] def FromString.ofToString (α : Type) [ToString α] [Enum α] : FromString α where
  fromString s := Id.run do
    let mut res : Option α := none
    for x in Enum.all α do
      if s == toString x then
        res := some x
    return res

def List.toExpr (type : Expr) : List Expr → MetaM Expr
  | [] => Meta.mkAppOptM ``List.nil #[some type]
  | e :: es => do Meta.mkAppM ``List.cons #[e, ← es.toExpr type]

/--
Produces roughly (where the list is `[(lhs1, rhs1), ...]`:
```
match var with
| lhs1 => rhs1
| lhs2 => rhs2
| ...
| _ => default
```
-/
def mkMatch (var : Expr) (default : Expr) : List (Expr × Expr) → MetaM Expr
  | [] => pure default
  | (comp, val) :: xs => do
    Meta.mkAppM
      ``cond #[← Meta.mkAppM ``BEq.beq #[var, comp], val, ← mkMatch var default xs]

open Qq

def mkFinMatch (l : List Expr) (var : Q(Fin $(l).length)) : Expr :=
  q($l[$var])

def elabEnum (name : Name) (names : List (Name × String)) : CommandElabM Unit := do
  let decl : Declaration :=
    mkEnumDeclaration name (names.map Prod.fst)
  liftCoreM <| do
    addDecl decl
    -- `addAndCompile` does not compile an inductive type, and the instances derived below cannot
    -- be compiled before it is; this is the step the `inductive` command itself takes.
    compileDecls #[name]
  liftTermElabM <| do
    mkCasesOn name
    mkCtorIdx name
  applyDerivingHandlers ``DecidableEq #[name]
  applyDerivingHandlers ``Hashable #[name]
  applyDerivingHandlers ``Enum #[name]
  let toString : Expr ← liftTermElabM <| do
    let val : Expr ←
      fromEnum name (names.toArray.map fun x ↦ .lit <| .strVal x.2) (.const ``String [])
    Meta.mkAppM ``ToString.mk #[val]
  elabInstance toString
  let fromString : Expr ← liftTermElabM <| do
    let val : Expr ←
      Meta.withLocalDecl `x BinderInfo.default (.const ``String []) fun x => do
        let body : Expr ← do
          mkMatch
            x
            (← Meta.mkAppOptM ``Option.none #[Expr.const name []])
            (← names.mapM fun y => do pure (.lit <| .strVal y.2,
              ← Meta.mkAppM ``Option.some #[.const (name ++ y.1) []]))
        Meta.mkLambdaFVars #[x] body
    Meta.mkAppM ``FromString.mk #[val]
  elabInstance fromString
  let indexing : Expr ← liftTermElabM <| do
    let app ← Meta.mkAppOptM ``Indexing.mk #[Expr.const name [],
      none, none, none, none, none]
    match (← Meta.inferType app).getForallArgs with
    | [(_name, type)] =>
      let e ← Meta.mkFreshExprMVar type
      _ ← Elab.runTactic e.mvarId! (← `(tactic| intro x; induction x <;> rfl))
      Meta.mkAppM' app #[e]
    | _ => throwError "Failed when constructing indexing instance."
  elabInstance indexing

/--
An integer primary key the database generates. A model field of this type becomes a single-column
auto-incrementing primary key, which an insert leaves out for the database to assign.

It is a `def` rather than a `structure` so that its values *are* the values of the column, which is
what the generated `HasTable` encoding needs, while still being a distinct head symbol for instance
resolution and for the field scan that finds the key.
-/
def AutoKey : Type := Int

instance : Repr AutoKey := inferInstanceAs (Repr Int)
instance : ToString AutoKey := inferInstanceAs (ToString Int)
instance : Inhabited AutoKey := inferInstanceAs (Inhabited Int)
instance : DecidableEq AutoKey := inferInstanceAs (DecidableEq Int)
instance : BEq AutoKey := inferInstanceAs (BEq Int)
instance (n : Nat) : OfNat AutoKey n := inferInstanceAs (OfNat Int n)
instance : FromString AutoKey := inferInstanceAs (FromString Int)

class HasDBType (α : Type) where
  type : DBType
  encoding : α ≃ type.Value

class HasColumn (α : Type) where
  column : Column
  encoding : α ≃ column.Value

instance : HasDBType Bool where
  type := .bool
  encoding := Db.Equiv.refl _

instance (n : Nat) : HasDBType (VarChar n) where
  type := .varchar n
  encoding := Db.Equiv.refl _

instance : HasDBType Int where
  type := .int
  encoding := Db.Equiv.refl _

instance : HasDBType String where
  type := .text
  encoding := Db.Equiv.refl _

instance : HasDBType Float where
  type := .float
  encoding := Db.Equiv.refl _

instance : HasColumn AutoKey where
  column := { type := .int, nullable := false, autoIncrement := true }
  encoding := Db.Equiv.refl _

instance (α : Type) [HasDBType α] : HasColumn α where
  column.type := HasDBType.type α
  column.nullable := false
  encoding := HasDBType.encoding

instance (α : Type) [HasDBType α] : HasColumn (Option α) where
  column.type := HasDBType.type α
  column.nullable := true
  encoding := HasDBType.encoding.optionCongr

/-- Add `HasTable` instance for `decl` with table `tableName`. -/
def generateHasTable (decl indexName tableName : Name) : CommandElabM Unit := do
  let fields ← getStructureArgs decl
  let equiv : Expr ← liftTermElabM <| do
    let entryType : Expr ← Meta.mkAppM ``Table.Entry #[.const tableName []]
    let toFun : Expr ← Meta.withLocalDecl `x BinderInfo.default (.const decl []) fun x => do
      let motive : Expr ←
        Meta.withLocalDecl `x BinderInfo.default (.const indexName []) fun x => do
          let body ← Meta.mkAppM ``Column.Value #[
            ← Meta.mkAppM ``Table.columns #[.const tableName [], x]
          ]
          Meta.mkLambdaFVars #[x] body
      let body : Expr ← do
        Meta.mkAppOptM ``Table.Entry.mk #[
          Expr.const tableName [],
          ← fromEnumWithMotive indexName
            (← (fields.toArray.mapM fun f => Meta.mkAppM (decl ++ f.1) #[x]))
            motive
        ]
      Meta.mkLambdaFVars #[x] body
    let invFun : Expr ← Meta.withLocalDecl `x BinderInfo.default entryType fun x => do
      -- The values function of the entry
      let valFun : Expr ← Meta.mkAppM ``Table.Entry.value #[x]
      let body : Expr ← do
        -- Construct term of structure
        Meta.mkAppM (decl ++ `mk)
          -- for every field of the structure
          (← fields.toArray.mapM
            fun f => do pure <|
            -- evaluate the values function
            ← Meta.mkAppM' valFun #[← Meta.mkAppM (indexName ++ f.1) #[]])
      Meta.mkLambdaFVars #[x] body
    let appEquiv ← Meta.mkAppOptM ``Db.Equiv.mk #[Expr.const decl [], entryType, toFun, invFun]
    match (← Meta.inferType appEquiv).getForallArgs with
    | [(_name₁, type₁), (_name₂, type₂)] =>
      let e₁ ← Meta.mkFreshExprMVar type₁
      _ ← Elab.runTactic e₁.mvarId!
        (← `(tactic| intro x; induction x <;> rfl))
      let e₂ ← Meta.mkFreshExprMVar type₂
      _ ← Elab.runTactic e₂.mvarId!
        (← `(tactic| intro x; induction x <;> ext y <;> induction y <;> rfl))
      Meta.mkAppM' appEquiv #[e₁, e₂]
    | _ => throwError "Failed when constructing `HasTable`."
  let inst : Expr ← liftTermElabM <|
    Meta.mkAppOptM ``HasTable.mk #[none, Expr.const tableName [], equiv]
  elabInstance inst

/--
Generate a `Table` for structure named `decl`.

`declaredKey` is the primary key the `@[model]` attribute named, as field names in the order they
are to be the key in; empty for a model that names none, whose key is then its `AutoKey` field, if
it has one, and nothing otherwise. A name that is not a field, a name given twice, a key beside an
`AutoKey` field, and a key over an `Option` field are all refused here, where the attribute is
written, rather than in the schema they would produce.
-/
def generateTable (decl : Name) (declaredKey : List String := []) : CommandElabM Unit := do
  let names ← getStructureArgs decl
  let indexName : Name := (s!"{decl}Index").toName
  let tableName : Name := (s!"{decl}Table").toName
  -- Add indexing type
  elabEnum indexName (names.map fun x ↦ (x.1, x.1.toString))
  -- Construct `Index → Column`
  let cols : Array Expr ← liftTermElabM <|
    names.toArray.mapM fun (_, type) ↦ do
      Meta.mkAppOptM ``HasColumn.column #[some type, none]
  let colMap : Expr ←
    liftTermElabM <| fromEnum indexName cols (.const ``Column [])
  -- The field of type `AutoKey`, if there is one, is the primary key. More than one is not a
  -- schema either backend can create: a generated column has to be the whole primary key.
  let keyFields := names.filter fun (_, type) => type.isConstOf ``AutoKey
  if keyFields.length > 1 then
    throwError m!"`{decl}` has more than one `AutoKey` field: \
      {String.intercalate ", " (keyFields.map (·.1.toString))}. A generated key has to be \
      the whole primary key, so at most one is allowed."
  -- A declared key names fields, in the order they are the key in. It is checked here rather than
  -- left to produce a `CREATE TABLE` naming a column that is not there.
  unless declaredKey.isEmpty do
    if !keyFields.isEmpty then
      throwError m!"`{decl}` declares a `primaryKey` over \
        {String.intercalate ", " (declaredKey.map (s!"`{·}`"))} and has the `AutoKey` field \
        `{keyFields.head!.1}`. A generated key has to be the whole primary key, so the two cannot \
        be combined: drop one of them."
    let mut seen : List String := []
    for name in declaredKey do
      let some field := names.find? (·.1.toString == name)
        | throwError m!"`{decl}` has no field `{name}`, which its `primaryKey` names. Its fields \
            are: {String.intercalate ", " (names.map (·.1.toString))}."
      if seen.contains name then
        throwError m!"`{decl}` names the field `{name}` twice in its `primaryKey`."
      -- An `Option` field is a nullable column, and a nullable primary key is not a key either
      -- backend keeps: PostgreSQL makes such a column `NOT NULL` behind the declaration, which
      -- introspection then reports back and `autoUpdate` proposes to undo on every run — with a
      -- `DROP NOT NULL` PostgreSQL refuses, so the schema never converges. SQLite is the other
      -- failure: it lets a `NULL` into a key column, so two rows whose key is `none` are two rows
      -- and `save` stores both.
      if field.2.isAppOf ``Option then
        throwError m!"the field `{name}` of `{decl}` is an `Option`, so it is a nullable column, \
          and its `primaryKey` names it. A primary key cannot be nullable: PostgreSQL makes such \
          a column `NOT NULL` behind the declaration and then refuses the `DROP NOT NULL` \
          `autoUpdate` proposes on every later run, and SQLite lets two rows carry `NULL` there, \
          which is two rows under one key. Drop the `Option`, or key the model on another field."
      seen := name :: seen
  -- The key as indices of the generated index type: the declared fields in the order given, or the
  -- generated one, or nothing.
  let keyIndices : List Name :=
    if declaredKey.isEmpty then keyFields.map (·.1)
    else declaredKey.filterMap fun name => (names.find? (·.1.toString == name)).map (·.1)
  -- Construct `Table` and add to environment
  let table : Expr ← liftTermElabM <| do
    let idx : Expr := .const indexName []
    let primaryKey ← List.asExpr idx (keyIndices.map fun n => .const (indexName ++ n) [])
    let unique ← Meta.mkAppOptM ``List.nil #[some (← Meta.mkAppM ``List #[idx])]
    let foreignKeys ← Meta.mkAppOptM ``List.nil #[some (← Meta.mkAppM ``ForeignKey #[idx])]
    -- A model declares no indexes: they are attached to the table afterwards, since which of a
    -- structure's fields are worth indexing is not something the structure says.
    let indexes ← Meta.mkAppOptM ``List.nil #[some (← Meta.mkAppM ``TableIndex #[idx])]
    Meta.mkAppOptM ``Table.mk
      #[some idx, none, some colMap, some primaryKey, some unique, some foreignKeys, some indexes]
  let tableDecl : Declaration :=
    .defnDecl
      { name := tableName
        levelParams := []
        type := .const ``Table []
        value := table
        hints := default
        safety := .safe }
  liftCoreM <| addAndCompile tableDecl
  generateHasTable decl indexName tableName

@[command_elab generateTableStx]
def generateTableElab : CommandElab
  | `(command| generate_table $decl) => generateTable decl.getId
  | _ => throwUnsupportedSyntax

section Example

structure Baz where
  val : Bool
  name : VarChar 10
  val2 : Int

generate_table Baz

example : (BazTable.columns .val).type = .bool := rfl
example : (BazTable.columns .val2).type = .int := rfl
example : Enum.encoding.invFun 0 = BazIndex.val := rfl

end Example

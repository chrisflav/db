import Batteries
import Db

/-! Compile check: `db` must coexist with all of Batteries in one environment. A root-level
declaration in db that Batteries also declares fails at import time. -/

def main : IO Unit := pure ()

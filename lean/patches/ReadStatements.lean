import Lean

/-! Export the elaborated *types*, not proof terms, from compiled modules.
Bound variables are de Bruijn indices. Omit binder names and source metadata.
This compares declaration types; the definitions they reference must be checked separately. -/
open Lean

partial def shape (e : Expr) : Json :=
  match e with
  | .bvar k => toJson k
  | .sort l => Json.arr #[toJson "sort", toJson (toString l)]
  | .const n us => Json.arr #[toJson "const", toJson n.toString, toJson (us.map toString)]
  | .app f x => Json.arr #[toJson "app", shape f, shape x]
  | .lam _ a b info => Json.arr #[toJson "lambda",toJson (reprStr info),shape a,shape b]
  | .forallE _ a b info => Json.arr #[toJson "forall",toJson (reprStr info),shape a,shape b]
  | .letE _ a v b _ => Json.arr #[toJson "let",shape a,shape v,shape b]
  | .lit l => Json.arr #[toJson "literal",toJson (reprStr l)]
  | .proj n k e => Json.arr #[toJson "proj",toJson n.toString,toJson k,shape e]
  | .mdata _ e => shape e
  | .fvar _ | .mvar _ => Json.null

def main (args : List String) : IO Unit := do
  let [path] := args | throw (.userError "expected a tab-separated list of file and theorem")
  for item in (← IO.FS.lines path) do
    let [file, thm] := item.splitOn "\t" | throw (.userError "malformed entry")
    let (m,_) ← readModuleData file
    let some info := m.constants.find? (fun ci => ci.name.toString == thm)
      | throw (.userError s!"not found: {thm}")
    let .thmInfo _ := info | throw (IO.userError s!"not a theorem: {thm}")
    IO.println (Json.arr #[toJson thm, toJson (info.levelParams.map toString),shape info.type]).compress

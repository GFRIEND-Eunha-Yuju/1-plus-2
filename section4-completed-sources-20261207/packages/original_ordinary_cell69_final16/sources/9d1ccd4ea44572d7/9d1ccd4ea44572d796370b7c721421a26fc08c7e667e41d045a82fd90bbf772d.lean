import Lean
open Lean

-- A diagnostic only: no acceptance and no target replay is performed here.
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then throw <| IO.userError "expected exact root names"
  initSearchPath (← findSysroot)
  let roots := args.toArray
  let env ← importModules (roots.map fun n => { module := n.toName }) {} 0
    (loadExts := false) (level := .private)
  let mut rows : Array Json := #[]
  for i in [:env.header.moduleNames.size] do
    let n := env.header.moduleNames[i]!
    let p ← findOLean n
    let md := env.header.moduleData[i]!
    rows := rows.push <| Json.mkObj [
      ("module", toJson n.toString), ("olean", toJson p.toString),
      ("imports", toJson (md.imports.map fun d => d.module.toString)),
      ("isModule", toJson md.isModule)]
  IO.println <| (Json.mkObj [
    ("schema", toJson "lean-private-closed-view06-diagnostic-v1"),
    ("roots", toJson roots), ("level", toJson "private"),
    ("count", toJson rows.size), ("modules", Json.arr rows)]).compress
  return 0

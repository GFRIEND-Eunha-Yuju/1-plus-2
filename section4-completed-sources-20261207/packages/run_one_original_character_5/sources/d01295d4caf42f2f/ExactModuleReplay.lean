/- The replayFromImports body below is copied byte-for-byte from the pinned LeanChecker source. Only target selection changes. -/
import Lean.CoreM
import Lean.Replay
open Lean

unsafe def replayFromImports (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  -- Load all module data parts (exported, server, private)
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  -- Collect constants from last ("most private") part, which subsumes all prior ones
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  env.freeRegions

/-- One exact target per fresh OS process. No prefix scan, async fanout, or --fresh. -/
unsafe def main (args : List String) : IO UInt32 := do
  let [arg] := args | throw <| IO.userError "exactly one module argument required"
  if arg.startsWith "-" || arg.startsWith "Section4Integration.Run2ShiftedEnvelope.Numeric" then
    throw <| IO.userError "flags and retained Numeric targets are forbidden"
  initSearchPath (← findSysroot)
  let m := arg.toName
  IO.println s!"EXACT_REPLAY_TARGET {m}"
  let f ← findOLean m
  IO.println s!"EXACT_REPLAY_PART {f}"
  let sf := OLeanLevel.server.adjustFileName f
  if (← sf.pathExists) then
    IO.println s!"EXACT_REPLAY_PART {sf}"
    let pf := OLeanLevel.private.adjustFileName f
    if (← pf.pathExists) then
      IO.println s!"EXACT_REPLAY_PART {pf}"
  replayFromImports m
  IO.println s!"EXACT_REPLAY_PASS {m}"
  return 0

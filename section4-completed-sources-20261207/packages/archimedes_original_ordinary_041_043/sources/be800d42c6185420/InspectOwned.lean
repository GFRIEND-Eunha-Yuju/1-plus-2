import VerifyRunThree4143RawV2
import Lean.Util.CollectAxioms
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000
open Lean Elab Command

-- Read only imported objects. No -o, no new theorem, no kernel replay here.
run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let wanted := ((← IO.FS.readFile "inputs/modules.txt").splitOn "\n").filter (· != "")
  unless wanted.length == 185 do throwError "Expected 185 exact owning modules"
  let mut idxNames : Std.HashMap Nat String := {}
  for mod in wanted do
    let some idx := env.getModuleIdx? mod.toName | throwError "Missing module {mod}"
    idxNames := idxNames.insert idx.toNat mod
  let owned := env.constants.fold (init := #[]) fun ns n _ =>
    match env.getModuleIdxFor? n with
    | some idx => if idxNames.contains idx.toNat then ns.push n else ns
    | none => ns
  unless owned.size == 38050 do throwError "Owned inventory count changed {owned.size}"
  let own := env.constants.fold (init := #[]) fun ns n _ =>
    if (env.getModuleIdxFor? n).isNone then ns.push n else ns
  unless own.isEmpty do throwError "Inspection added declarations {own}"
  for (target, expected) in runThree4143ExpectedTypes do
    let some t := env.checked.get.find? target | throwError "Missing target {target}"
    let some e := env.checked.get.find? expected | throwError "Missing expected {expected}"
    unless t.type == e.type do throwError "Exact source contract changed {target}"
    logInfo m!"EXACT_TYPE_CONTRACT {target}"
  let out ← IO.FS.Handle.mk "reports/RAW-GRAPH.jsonl" .write
  let js := Json.str
  let ja := fun (a : Array Name) => Json.arr ((a.qsort Name.lt).map (fun n => js n.toString))
  let mut roots : Array Name := #[]
  let mut aliases : Nat := 0
  for n in owned.qsort Name.lt do
    let some ci := env.find? n | throwError "Missing owned {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing owner {n}"
    let some mod := idxNames[idx.toNat]? | throwError "Unexpected module {n}"
    if ci.isUnsafe || ci.isPartial then
      unless n == `Section4.RunThree4143Fold.counts._unsafe_rec do
        throwError "Unexpected unsafe/partial owned {n}"
      let base := `Section4.RunThree4143Fold.counts
      let some b := env.find? base | throwError "Missing alias base"
      unless !b.isUnsafe && !b.isPartial && ci.type == b.type && ci.levelParams == b.levelParams && env.getModuleIdxFor? base == some idx do
        throwError "Alias correspondence changed"
      aliases := aliases + 1
      out.putStrLn ((Json.arr #[js "alias",js n.toString,js mod,js base.toString]).compress)
    else
      roots := roots.push n
      out.putStrLn ((Json.arr #[js "owned",js n.toString,js mod]).compress)
  unless aliases == 1 && roots.size == 38049 do throwError "Alias/root count changed"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "Missing raw kernel declaration {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial raw declaration {n}"
    let mut ctors : Array Name := #[]
    let kind := match ci with
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quotient"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
    match ci with
    | .axiomInfo _ => unless allowed.contains n do throwError "Non-whitelisted axiom {n}"
    | .inductInfo v => ctors := v.ctors.toArray
    | _ => pure ()
    let te := ci.type.getUsedConstants
    let ve := match ci.value? (allowOpaque := true) with
      | some value => value.getUsedConstants
      | none => #[]
    todo := todo ++ te ++ ve ++ ctors
    out.putStrLn ((Json.arr #[js "node",js n.toString,js kind,Json.bool ci.isUnsafe,Json.bool ci.isPartial,ja te,ja ve,ja ctors]).compress)
    count := count + 1
    if count % 50000 == 0 then logInfo m!"EXPORTED_RAW_NODES {count}"
  out.flush
  unless count == 363323 do throwError "Raw union identity changed {count}"
  logInfo m!"INSPECTION_EXPORT_PASS owned={owned.size} roots={roots.size} aliases={aliases} raw={count}"

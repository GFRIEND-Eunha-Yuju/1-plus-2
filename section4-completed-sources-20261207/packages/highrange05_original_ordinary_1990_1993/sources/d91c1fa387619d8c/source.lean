import Section4Integration.HighRange05Stage310
import Section4Integration.HighRange05Cell1990Certificate
import Section4Integration.HighRange05Cell1990Data
import Section4Integration.HighRange05Scale
import Section4Integration.HighRange05Error
import Section4Integration.HighRange05Cell1990Final
import Section4Integration.HighRange05Stage314
import Section4Integration.HighRange05Cell1991Certificate
import Section4Integration.HighRange05Cell1991Data
import Section4Integration.HighRange05Cell1991Final
import Section4Integration.HighRange05Stage318
import Section4Integration.HighRange05Cell1992Certificate
import Section4Integration.HighRange05Cell1992Data
import Section4Integration.HighRange05Cell1992Final
import Section4Integration.HighRange05Stage322
import Section4Integration.HighRange05Cell1993Certificate
import Section4Integration.HighRange05Cell1993Data
import Section4Integration.HighRange05Cell1993Final
import Section4Integration.HighRange05OriginalRange
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`Section4Integration.HighRange05Stage310, `Section4Integration.HighRange05Cell1990Certificate, `Section4Integration.HighRange05Cell1990Data, `Section4Integration.HighRange05Scale, `Section4Integration.HighRange05Error, `Section4Integration.HighRange05Cell1990Final, `Section4Integration.HighRange05Stage314, `Section4Integration.HighRange05Cell1991Certificate, `Section4Integration.HighRange05Cell1991Data, `Section4Integration.HighRange05Cell1991Final, `Section4Integration.HighRange05Stage318, `Section4Integration.HighRange05Cell1992Certificate, `Section4Integration.HighRange05Cell1992Data, `Section4Integration.HighRange05Cell1992Final, `Section4Integration.HighRange05Stage322, `Section4Integration.HighRange05Cell1993Certificate, `Section4Integration.HighRange05Cell1993Data, `Section4Integration.HighRange05Cell1993Final, `Section4Integration.HighRange05OriginalRange]
  unless env.header.modules.size == env.header.moduleData.size do
    throwError "Imported module/data length mismatch"
  let mut owned : Array Name := #[]
  let mut ownedSeen : NameSet := {}
  let mut occurrenceCount := 0
  let mut checkedModules : Array Name := #[]
  for (imp, loaded) in env.header.modules.zip env.header.moduleData do
    if modules.contains imp.module then
      let selected ← findOLean imp.module
      let (disk, region) ← readModuleData selected
      unless loaded.constants == disk.constants &&
          loaded.constNames == disk.constNames && loaded.imports == disk.imports &&
          loaded.isModule == disk.isModule do
        throwError "Loaded module differs from selected object {imp.module}"
      unless loaded.constNames.size == loaded.constants.size do
        throwError "Name/constant length mismatch {imp.module}"
      for (n, ci) in loaded.constNames.zip loaded.constants do
        let some actual := env.find? n | throwError "Missing file declaration {n}"
        unless actual == ci do
          throwError "Environment declaration differs from file {imp.module}: {n}"
        if ownedSeen.contains n then
          logInfo m!"HIGH_RANGE_05_SHARED_DECLARATION {imp.module} {n} constants=true"
        else
          ownedSeen := ownedSeen.insert n
          owned := owned.push n
      occurrenceCount := occurrenceCount + loaded.constants.size
      checkedModules := checkedModules.push imp.module
      logInfo m!"HIGH_RANGE_05_MODULE_OWNED {imp.module} {loaded.constNames.size}"
      logInfo m!"HIGH_RANGE_05_SELECTED_OWNED_EXACT {imp.module} constants=true constNames=true imports=true roots=true count={disk.constants.size} path={selected}"
      let _ := region
  unless checkedModules.size == modules.size do
    throwError "Not all owned modules were checked"
  logInfo m!"HIGH_RANGE_05_FILE_DECLARATION_OCCURRENCES {occurrenceCount}"
  for n in owned.qsort Name.lt do
    logInfo m!"HIGH_RANGE_05_OWNED_ROOT {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let apis := #[`Section4Integration.HighRange05.Cell1990.original_cell1990_ordinary, `Section4Integration.HighRange05.Cell1990.cell_error_numeric, `Section4Integration.HighRange05.Cell1990.main_gap_numeric, `Section4Integration.HighRange05.Cell1990.main_error_numeric, `Section4Integration.HighRange05.Cell1990.middle_numeric, `Section4Integration.HighRange05.Cell1990.middleCert_all, `Section4Integration.HighRange05.Cell1990.middleUnits_sum, `Section4Integration.HighRange05.Cell1990.original_cell_index, `Section4Integration.HighRange05.Cell1990.original_cell_strategy, `Section4Integration.HighRange05.Cell1990.original_cell_z, `Section4Integration.HighRange05.Cell1990.original_cell_y, `Section4Integration.HighRange05.Cell1991.original_cell1991_ordinary, `Section4Integration.HighRange05.Cell1991.cell_error_numeric, `Section4Integration.HighRange05.Cell1991.main_gap_numeric, `Section4Integration.HighRange05.Cell1991.main_error_numeric, `Section4Integration.HighRange05.Cell1991.middle_numeric, `Section4Integration.HighRange05.Cell1991.middleCert_all, `Section4Integration.HighRange05.Cell1991.middleUnits_sum, `Section4Integration.HighRange05.Cell1991.original_cell_index, `Section4Integration.HighRange05.Cell1991.original_cell_strategy, `Section4Integration.HighRange05.Cell1991.original_cell_z, `Section4Integration.HighRange05.Cell1991.original_cell_y, `Section4Integration.HighRange05.Cell1992.original_cell1992_ordinary, `Section4Integration.HighRange05.Cell1992.cell_error_numeric, `Section4Integration.HighRange05.Cell1992.main_gap_numeric, `Section4Integration.HighRange05.Cell1992.main_error_numeric, `Section4Integration.HighRange05.Cell1992.middle_numeric, `Section4Integration.HighRange05.Cell1992.middleCert_all, `Section4Integration.HighRange05.Cell1992.middleUnits_sum, `Section4Integration.HighRange05.Cell1992.original_cell_index, `Section4Integration.HighRange05.Cell1992.original_cell_strategy, `Section4Integration.HighRange05.Cell1992.original_cell_z, `Section4Integration.HighRange05.Cell1992.original_cell_y, `Section4Integration.HighRange05.Cell1993.original_cell1993_ordinary, `Section4Integration.HighRange05.Cell1993.cell_error_numeric, `Section4Integration.HighRange05.Cell1993.main_gap_numeric, `Section4Integration.HighRange05.Cell1993.main_error_numeric, `Section4Integration.HighRange05.Cell1993.middle_numeric, `Section4Integration.HighRange05.Cell1993.middleCert_all, `Section4Integration.HighRange05.Cell1993.middleUnits_sum, `Section4Integration.HighRange05.Cell1993.original_cell_index, `Section4Integration.HighRange05.Cell1993.original_cell_strategy, `Section4Integration.HighRange05.Cell1993.original_cell_z, `Section4Integration.HighRange05.Cell1993.original_cell_y, `Section4Integration.HighRange05.original_cells1990_1993_ordinary, `Section4Integration.HighRange05.middle_scale_offset_three, `Section4Integration.HighRange05.exp_cellError_offset_three, `Section4Integration.HighRange05.actual_count310, `Section4Integration.HighRange05.actual_gap310, `Section4Integration.HighRange05.actual_count314, `Section4Integration.HighRange05.actual_gap314, `Section4Integration.HighRange05.actual_count318, `Section4Integration.HighRange05.actual_gap318, `Section4Integration.HighRange05.actual_count322, `Section4Integration.HighRange05.actual_gap322]
  for n in apis do
    unless owned.contains n do throwError "Missing required owned API {n}"
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do
      throwError "Unapproved transitive API axioms {n}: {deps}"
    logInfo m!"HIGH_RANGE_05_API_AXIOMS {n} {deps}"
  let mut todo := owned
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing transitive constant {n}"
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ => axioms := axioms.insert n
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.all.toArray ++ v.ctors.toArray
    | .ctorInfo v => todo := todo.push v.induct
    | .recInfo v =>
      todo := todo ++ v.all.toArray
      for rule in v.rules do
        todo := todo ++ rule.rhs.getUsedConstants
        todo := todo.push rule.ctor
    | _ => pure ()
  let axs := axioms.toArray.qsort Name.lt
  unless axs.all (allowed.contains ·) do
    throwError "All-owned body traversal found unapproved axioms {axs}"
  for n in owned do
    unless seen.contains n do throwError "Unvisited owned root {n}"
  unless seen.contains `Section4Integration.CheckedGRH.manuscript_grh do
    throwError "Missing actual checked GRH proof"
  if seen.contains `ChenSections.manuscript_grh then
    throwError "Legacy unchecked GRH selected"
  logInfo "HIGH_RANGE_05_CHECKED_GRH_BODY_DEPENDENCY"
  logInfo m!"HIGH_RANGE_05_BODY_GRAPH_CONSTANTS {seen.toArray.size}"
  logInfo m!"HIGH_RANGE_05_BODY_GRAPH_AXIOMS {axs}"
  logInfo m!"HIGH_RANGE_05_OWNED_DECLARATIONS {owned.size}"
  for n in env.header.moduleNames do logInfo m!"IMPORTED_MODULE {n}"
  unless env.header.modules.size == env.header.moduleData.size do
    throwError "Imported module/data length mismatch"
  let pathsFile := (← IO.getEnv "ACTUAL_IMPORT_PATH_TSV").getD "/data1/home/zhuty/finite-agent-ordinary-linear-bridge-20261205/finite-cell80/highrange-extension05/reports/selected-imports-downrange1990_1993.tsv"
  let pathsHandle ← IO.FS.Handle.mk pathsFile .write
  for (imp, loaded) in env.header.modules.zip env.header.moduleData do
    let selected ← findOLean imp.module
    pathsHandle.putStrLn s!"{imp.module}\t{selected}"
  pathsHandle.flush
  logInfo m!"HIGH_RANGE_05_SELECTED_IMPORTS {env.header.modules.size}"
  logInfo "HIGH_RANGE_05_ALL_OWNED_TRANSITIVELY_AUDITED"

#check Section4Integration.HighRange05.Cell1990.original_cell1990_ordinary
#check Section4Integration.HighRange05.Cell1990.cell_error_numeric
#check Section4Integration.HighRange05.Cell1990.main_gap_numeric
#check Section4Integration.HighRange05.Cell1990.main_error_numeric
#check Section4Integration.HighRange05.Cell1990.middle_numeric
#check Section4Integration.HighRange05.Cell1990.middleCert_all
#check Section4Integration.HighRange05.Cell1990.middleUnits_sum
#check Section4Integration.HighRange05.Cell1990.original_cell_index
#check Section4Integration.HighRange05.Cell1990.original_cell_strategy
#check Section4Integration.HighRange05.Cell1990.original_cell_z
#check Section4Integration.HighRange05.Cell1990.original_cell_y
#check Section4Integration.HighRange05.Cell1991.original_cell1991_ordinary
#check Section4Integration.HighRange05.Cell1991.cell_error_numeric
#check Section4Integration.HighRange05.Cell1991.main_gap_numeric
#check Section4Integration.HighRange05.Cell1991.main_error_numeric
#check Section4Integration.HighRange05.Cell1991.middle_numeric
#check Section4Integration.HighRange05.Cell1991.middleCert_all
#check Section4Integration.HighRange05.Cell1991.middleUnits_sum
#check Section4Integration.HighRange05.Cell1991.original_cell_index
#check Section4Integration.HighRange05.Cell1991.original_cell_strategy
#check Section4Integration.HighRange05.Cell1991.original_cell_z
#check Section4Integration.HighRange05.Cell1991.original_cell_y
#check Section4Integration.HighRange05.Cell1992.original_cell1992_ordinary
#check Section4Integration.HighRange05.Cell1992.cell_error_numeric
#check Section4Integration.HighRange05.Cell1992.main_gap_numeric
#check Section4Integration.HighRange05.Cell1992.main_error_numeric
#check Section4Integration.HighRange05.Cell1992.middle_numeric
#check Section4Integration.HighRange05.Cell1992.middleCert_all
#check Section4Integration.HighRange05.Cell1992.middleUnits_sum
#check Section4Integration.HighRange05.Cell1992.original_cell_index
#check Section4Integration.HighRange05.Cell1992.original_cell_strategy
#check Section4Integration.HighRange05.Cell1992.original_cell_z
#check Section4Integration.HighRange05.Cell1992.original_cell_y
#check Section4Integration.HighRange05.Cell1993.original_cell1993_ordinary
#check Section4Integration.HighRange05.Cell1993.cell_error_numeric
#check Section4Integration.HighRange05.Cell1993.main_gap_numeric
#check Section4Integration.HighRange05.Cell1993.main_error_numeric
#check Section4Integration.HighRange05.Cell1993.middle_numeric
#check Section4Integration.HighRange05.Cell1993.middleCert_all
#check Section4Integration.HighRange05.Cell1993.middleUnits_sum
#check Section4Integration.HighRange05.Cell1993.original_cell_index
#check Section4Integration.HighRange05.Cell1993.original_cell_strategy
#check Section4Integration.HighRange05.Cell1993.original_cell_z
#check Section4Integration.HighRange05.Cell1993.original_cell_y
#check Section4Integration.HighRange05.original_cells1990_1993_ordinary
#check Section4Integration.HighRange05.middle_scale_offset_three
#check Section4Integration.HighRange05.exp_cellError_offset_three
#check Section4Integration.HighRange05.actual_count310
#check Section4Integration.HighRange05.actual_gap310
#check Section4Integration.HighRange05.actual_count314
#check Section4Integration.HighRange05.actual_gap314
#check Section4Integration.HighRange05.actual_count318
#check Section4Integration.HighRange05.actual_gap318
#check Section4Integration.HighRange05.actual_count322
#check Section4Integration.HighRange05.actual_gap322

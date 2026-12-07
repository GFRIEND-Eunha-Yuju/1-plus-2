import Section4Integration.HighRange10Stage234
import Section4Integration.HighRange10TightFee
import Section4Integration.HighRange10TightTransport
import Section4Integration.HighRange10QuarterError
import Section4Integration.HighRange10QuarterBin
import Section4Integration.HighRange10QuarterLedger
import Section4Integration.HighRange10Cell1968Data
import Section4Integration.HighRange10Cell1968Certificate
import Section4Integration.HighRange10Cell1968Final
import Section4Integration.HighRange10OriginalRange
import Section4Integration.HighRange10Stage254
import Section4Integration.HighRange10Cell1974Data
import Section4Integration.HighRange10Cell1974Certificate
import Section4Integration.HighRange10Cell1974Final
import Section4Integration.HighRange10OriginalBatch
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`Section4Integration.HighRange10Stage234, `Section4Integration.HighRange10TightFee, `Section4Integration.HighRange10TightTransport, `Section4Integration.HighRange10QuarterError, `Section4Integration.HighRange10QuarterBin, `Section4Integration.HighRange10QuarterLedger, `Section4Integration.HighRange10Cell1968Data, `Section4Integration.HighRange10Cell1968Certificate, `Section4Integration.HighRange10Cell1968Final, `Section4Integration.HighRange10OriginalRange, `Section4Integration.HighRange10Stage254, `Section4Integration.HighRange10Cell1974Data, `Section4Integration.HighRange10Cell1974Certificate, `Section4Integration.HighRange10Cell1974Final, `Section4Integration.HighRange10OriginalBatch]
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
          logInfo m!"HIGH_RANGE_10_SHARED_DECLARATION {imp.module} {n} constants=true"
        else
          ownedSeen := ownedSeen.insert n
          owned := owned.push n
      occurrenceCount := occurrenceCount + loaded.constants.size
      checkedModules := checkedModules.push imp.module
      logInfo m!"HIGH_RANGE_10_MODULE_OWNED {imp.module} {loaded.constNames.size}"
      logInfo m!"HIGH_RANGE_10_SELECTED_OWNED_EXACT {imp.module} constants=true constNames=true imports=true roots=true count={disk.constants.size} path={selected}"
      let _ := region
  unless checkedModules.size == modules.size do
    throwError "Not all owned modules were checked"
  logInfo m!"HIGH_RANGE_10_FILE_DECLARATION_OCCURRENCES {occurrenceCount}"
  for n in owned.qsort Name.lt do
    logInfo m!"HIGH_RANGE_10_OWNED_ROOT {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let apis := #[`Section4Integration.HighRange10.actual_count234, `Section4Integration.HighRange10.actual_gap234, `Section4Integration.HighRange10.Tight.primitiveFee_le_reserved, `Section4Integration.HighRange10.Tight.sourceA_le_reserved, `Section4Integration.HighRange10.Tight.lowerFee_le_reserved, `Section4Integration.HighRange10.Tight.ordinary_lower_full_table, `Section4Integration.HighRange10.Tight.normalized_fee_le_cell, `Section4Integration.HighRange10.Tight.binDebit_upper, `Section4Integration.HighRange10.Quarter.exp_neg_quarter_upper, `Section4Integration.HighRange10.Quarter.exp_cellError_quarters, `Section4Integration.HighRange10.Quarter.harmonic_quarter_upper, `Section4Integration.HighRange10.Quarter.prime_count_quarter_upper, `Section4Integration.HighRange10.Quarter.certified_quarter_bin_upper, `Section4Integration.HighRange10.Quarter.middle_quarter_grid, `Section4Integration.HighRange10.Quarter.ordinary_from_paid_quarter_ledger, `Section4Integration.HighRange10.Cell1968.original_cell1968_ordinary, `Section4Integration.HighRange10.Cell1968.actual_ordinary_2440_2475, `Section4Integration.HighRange10.Cell1968.cell_error_numeric, `Section4Integration.HighRange10.Cell1968.fee_rounding, `Section4Integration.HighRange10.Cell1968.middle_level, `Section4Integration.HighRange10.Cell1968.main_gap_numeric, `Section4Integration.HighRange10.Cell1968.main_error_numeric, `Section4Integration.HighRange10.Cell1968.middle_bin_numeric, `Section4Integration.HighRange10.Cell1968.middle_numeric, `Section4Integration.HighRange10.Cell1968.middleCert_all, `Section4Integration.HighRange10.Cell1968.middleUnits_sum, `Section4Integration.HighRange10.Cell1968.original_cell_index, `Section4Integration.HighRange10.Cell1968.original_cell_strategy, `Section4Integration.HighRange10.Cell1968.original_cell_z, `Section4Integration.HighRange10.Cell1968.original_cell_y, `Section4Integration.HighRange10.original_cell1968_indexed_ordinary, `Section4Integration.HighRange10.actual_count254, `Section4Integration.HighRange10.actual_gap254, `Section4Integration.HighRange10.Cell1974.original_cell1974_ordinary, `Section4Integration.HighRange10.Cell1974.actual_ordinary_2650_2685, `Section4Integration.HighRange10.Cell1974.cell_error_numeric, `Section4Integration.HighRange10.Cell1974.fee_rounding, `Section4Integration.HighRange10.Cell1974.middle_level, `Section4Integration.HighRange10.Cell1974.main_gap_numeric, `Section4Integration.HighRange10.Cell1974.main_error_numeric, `Section4Integration.HighRange10.Cell1974.middle_bin_numeric, `Section4Integration.HighRange10.Cell1974.middle_numeric, `Section4Integration.HighRange10.Cell1974.middleCert_all, `Section4Integration.HighRange10.Cell1974.middleUnits_sum, `Section4Integration.HighRange10.Cell1974.original_cell_index, `Section4Integration.HighRange10.Cell1974.original_cell_strategy, `Section4Integration.HighRange10.Cell1974.original_cell_z, `Section4Integration.HighRange10.Cell1974.original_cell_y, `Section4Integration.HighRange10.original_cell1974_indexed_ordinary, `Section4Integration.HighRange10.original_cells1968_1974_ordinary]
  for n in apis do
    unless owned.contains n do throwError "Missing required owned API {n}"
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do
      throwError "Unapproved transitive API axioms {n}: {deps}"
    logInfo m!"HIGH_RANGE_10_API_AXIOMS {n} {deps}"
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
  logInfo "HIGH_RANGE_10_CHECKED_GRH_BODY_DEPENDENCY"
  logInfo m!"HIGH_RANGE_10_BODY_GRAPH_CONSTANTS {seen.toArray.size}"
  logInfo m!"HIGH_RANGE_10_BODY_GRAPH_AXIOMS {axs}"
  logInfo m!"HIGH_RANGE_10_OWNED_DECLARATIONS {owned.size}"
  for n in env.header.moduleNames do logInfo m!"IMPORTED_MODULE {n}"
  unless env.header.modules.size == env.header.moduleData.size do
    throwError "Imported module/data length mismatch"
  let pathsFile := (← IO.getEnv "ACTUAL_IMPORT_PATH_TSV").getD "/data1/home/zhuty/finite-agent-ordinary-linear-bridge-20261205/finite-cell80/highrange-extension10/reports/selected-imports-original1968_1974-quarter-tight.tsv"
  let pathsHandle ← IO.FS.Handle.mk pathsFile .write
  for (imp, loaded) in env.header.modules.zip env.header.moduleData do
    let selected ← findOLean imp.module
    pathsHandle.putStrLn s!"{imp.module}\t{selected}"
  pathsHandle.flush
  logInfo m!"HIGH_RANGE_10_SELECTED_IMPORTS {env.header.modules.size}"
  logInfo "HIGH_RANGE_10_ALL_OWNED_TRANSITIVELY_AUDITED"

set_option pp.all true in
#check Section4Integration.HighRange10.actual_count234
set_option pp.all true in
#check Section4Integration.HighRange10.actual_gap234
set_option pp.all true in
#check Section4Integration.HighRange10.Tight.primitiveFee_le_reserved
set_option pp.all true in
#check Section4Integration.HighRange10.Tight.sourceA_le_reserved
set_option pp.all true in
#check Section4Integration.HighRange10.Tight.lowerFee_le_reserved
set_option pp.all true in
#check Section4Integration.HighRange10.Tight.ordinary_lower_full_table
set_option pp.all true in
#check Section4Integration.HighRange10.Tight.normalized_fee_le_cell
set_option pp.all true in
#check Section4Integration.HighRange10.Tight.binDebit_upper
set_option pp.all true in
#check Section4Integration.HighRange10.Quarter.exp_neg_quarter_upper
set_option pp.all true in
#check Section4Integration.HighRange10.Quarter.exp_cellError_quarters
set_option pp.all true in
#check Section4Integration.HighRange10.Quarter.harmonic_quarter_upper
set_option pp.all true in
#check Section4Integration.HighRange10.Quarter.prime_count_quarter_upper
set_option pp.all true in
#check Section4Integration.HighRange10.Quarter.certified_quarter_bin_upper
set_option pp.all true in
#check Section4Integration.HighRange10.Quarter.middle_quarter_grid
set_option pp.all true in
#check Section4Integration.HighRange10.Quarter.ordinary_from_paid_quarter_ledger
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.original_cell1968_ordinary
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.actual_ordinary_2440_2475
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.cell_error_numeric
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.fee_rounding
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.middle_level
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.main_gap_numeric
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.main_error_numeric
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.middle_bin_numeric
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.middle_numeric
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.middleCert_all
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.middleUnits_sum
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.original_cell_index
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.original_cell_strategy
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.original_cell_z
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1968.original_cell_y
set_option pp.all true in
#check Section4Integration.HighRange10.original_cell1968_indexed_ordinary
set_option pp.all true in
#check Section4Integration.HighRange10.actual_count254
set_option pp.all true in
#check Section4Integration.HighRange10.actual_gap254
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.original_cell1974_ordinary
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.actual_ordinary_2650_2685
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.cell_error_numeric
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.fee_rounding
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.middle_level
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.main_gap_numeric
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.main_error_numeric
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.middle_bin_numeric
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.middle_numeric
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.middleCert_all
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.middleUnits_sum
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.original_cell_index
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.original_cell_strategy
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.original_cell_z
set_option pp.all true in
#check Section4Integration.HighRange10.Cell1974.original_cell_y
set_option pp.all true in
#check Section4Integration.HighRange10.original_cell1974_indexed_ordinary
set_option pp.all true in
#check Section4Integration.HighRange10.original_cells1968_1974_ordinary

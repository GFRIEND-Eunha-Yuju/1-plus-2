import Section4Integration.HighRange03TightError
import Section4Integration.HighRange03TightRational
import Section4Integration.HighRange03TightBin
import Section4Integration.HighRange03Cell1994Data
import Section4Integration.HighRange03Stage326
import Section4Integration.HighRange03Cell1994Certificate
import Section4Integration.HighRange03Cell1994Final
import Section4Integration.HighRange03Cell1995Data
import Section4Integration.HighRange03Stage330
import Section4Integration.HighRange03Cell1995Certificate
import Section4Integration.HighRange03Cell1995Final
import Section4Integration.HighRange03Cell1996Data
import Section4Integration.HighRange03Stage334
import Section4Integration.HighRange03Cell1996Certificate
import Section4Integration.HighRange03Cell1996Final
import Section4Integration.HighRange03Cell1997Data
import Section4Integration.HighRange03Stage336
import Section4Integration.HighRange03Cell1997Certificate
import Section4Integration.HighRange03Cell1997Final
import Section4Integration.HighRange03Cell1998Data
import Section4Integration.HighRange03Stage340
import Section4Integration.HighRange03Cell1998Certificate
import Section4Integration.HighRange03Cell1998Final
import Section4Integration.HighRange03Cell1999Data
import Section4Integration.HighRange03Stage344
import Section4Integration.HighRange03Cell1999Certificate
import Section4Integration.HighRange03Cell1999Final
import Section4Integration.HighRange03Cell2000Data
import Section4Integration.HighRange03Stage350
import Section4Integration.HighRange03Cell2000Certificate
import Section4Integration.HighRange03Cell2000Final
import Section4Integration.HighRange03Cell2001Data
import Section4Integration.HighRange03Stage354
import Section4Integration.HighRange03Cell2001Certificate
import Section4Integration.HighRange03Cell2001Final
import Section4Integration.HighRange03Cell2002Data
import Section4Integration.HighRange03Stage360
import Section4Integration.HighRange03Cell2002Certificate
import Section4Integration.HighRange03Cell2002Final
import Section4Integration.HighRange03Cell2003Data
import Section4Integration.HighRange03Stage364
import Section4Integration.HighRange03Cell2003Certificate
import Section4Integration.HighRange03Cell2003Final
import Section4Integration.HighRange03Cell2004Data
import Section4Integration.HighRange03Stage368
import Section4Integration.HighRange03Cell2004Certificate
import Section4Integration.HighRange03Cell2004Final
import Section4Integration.HighRange03Cell2005Data
import Section4Integration.HighRange03Stage374
import Section4Integration.HighRange03Cell2005Certificate
import Section4Integration.HighRange03Cell2005Final
import Section4Integration.HighRange03Cell2006Data
import Section4Integration.HighRange03Stage378
import Section4Integration.HighRange03Cell2006Certificate
import Section4Integration.HighRange03Cell2006Final
import Section4Integration.HighRange03Cell2007Data
import Section4Integration.HighRange03Stage384
import Section4Integration.HighRange03Cell2007Certificate
import Section4Integration.HighRange03Cell2007Final
import Section4Integration.HighRange03Cell2008Data
import Section4Integration.HighRange03Stage388
import Section4Integration.HighRange03Cell2008Certificate
import Section4Integration.HighRange03Cell2008Final
import Section4Integration.HighRange03Cell2009Data
import Section4Integration.HighRange03Stage392
import Section4Integration.HighRange03Cell2009Certificate
import Section4Integration.HighRange03Cell2009Final
import Section4Integration.HighRange03OriginalRange
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`Section4Integration.HighRange03TightError, `Section4Integration.HighRange03TightRational, `Section4Integration.HighRange03TightBin, `Section4Integration.HighRange03Cell1994Data, `Section4Integration.HighRange03Stage326, `Section4Integration.HighRange03Cell1994Certificate, `Section4Integration.HighRange03Cell1994Final, `Section4Integration.HighRange03Cell1995Data, `Section4Integration.HighRange03Stage330, `Section4Integration.HighRange03Cell1995Certificate, `Section4Integration.HighRange03Cell1995Final, `Section4Integration.HighRange03Cell1996Data, `Section4Integration.HighRange03Stage334, `Section4Integration.HighRange03Cell1996Certificate, `Section4Integration.HighRange03Cell1996Final, `Section4Integration.HighRange03Cell1997Data, `Section4Integration.HighRange03Stage336, `Section4Integration.HighRange03Cell1997Certificate, `Section4Integration.HighRange03Cell1997Final, `Section4Integration.HighRange03Cell1998Data, `Section4Integration.HighRange03Stage340, `Section4Integration.HighRange03Cell1998Certificate, `Section4Integration.HighRange03Cell1998Final, `Section4Integration.HighRange03Cell1999Data, `Section4Integration.HighRange03Stage344, `Section4Integration.HighRange03Cell1999Certificate, `Section4Integration.HighRange03Cell1999Final, `Section4Integration.HighRange03Cell2000Data, `Section4Integration.HighRange03Stage350, `Section4Integration.HighRange03Cell2000Certificate, `Section4Integration.HighRange03Cell2000Final, `Section4Integration.HighRange03Cell2001Data, `Section4Integration.HighRange03Stage354, `Section4Integration.HighRange03Cell2001Certificate, `Section4Integration.HighRange03Cell2001Final, `Section4Integration.HighRange03Cell2002Data, `Section4Integration.HighRange03Stage360, `Section4Integration.HighRange03Cell2002Certificate, `Section4Integration.HighRange03Cell2002Final, `Section4Integration.HighRange03Cell2003Data, `Section4Integration.HighRange03Stage364, `Section4Integration.HighRange03Cell2003Certificate, `Section4Integration.HighRange03Cell2003Final, `Section4Integration.HighRange03Cell2004Data, `Section4Integration.HighRange03Stage368, `Section4Integration.HighRange03Cell2004Certificate, `Section4Integration.HighRange03Cell2004Final, `Section4Integration.HighRange03Cell2005Data, `Section4Integration.HighRange03Stage374, `Section4Integration.HighRange03Cell2005Certificate, `Section4Integration.HighRange03Cell2005Final, `Section4Integration.HighRange03Cell2006Data, `Section4Integration.HighRange03Stage378, `Section4Integration.HighRange03Cell2006Certificate, `Section4Integration.HighRange03Cell2006Final, `Section4Integration.HighRange03Cell2007Data, `Section4Integration.HighRange03Stage384, `Section4Integration.HighRange03Cell2007Certificate, `Section4Integration.HighRange03Cell2007Final, `Section4Integration.HighRange03Cell2008Data, `Section4Integration.HighRange03Stage388, `Section4Integration.HighRange03Cell2008Certificate, `Section4Integration.HighRange03Cell2008Final, `Section4Integration.HighRange03Cell2009Data, `Section4Integration.HighRange03Stage392, `Section4Integration.HighRange03Cell2009Certificate, `Section4Integration.HighRange03Cell2009Final, `Section4Integration.HighRange03OriginalRange]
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
          logInfo m!"HIGH_RANGE_03_SHARED_DECLARATION {imp.module} {n} constants=true"
        else
          ownedSeen := ownedSeen.insert n
          owned := owned.push n
      occurrenceCount := occurrenceCount + loaded.constants.size
      checkedModules := checkedModules.push imp.module
      logInfo m!"HIGH_RANGE_03_MODULE_OWNED {imp.module} {loaded.constNames.size}"
      logInfo m!"HIGH_RANGE_03_SELECTED_OWNED_EXACT {imp.module} constants=true constNames=true imports=true roots=true count={disk.constants.size} path={selected}"
      let _ := region
  unless checkedModules.size == modules.size do
    throwError "Not all owned modules were checked"
  logInfo m!"HIGH_RANGE_03_FILE_DECLARATION_OCCURRENCES {occurrenceCount}"
  for n in owned.qsort Name.lt do
    logInfo m!"HIGH_RANGE_03_OWNED_ROOT {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let apis := #[`Section4Integration.HighRange03.Cell1994.original_cell1994_ordinary, `Section4Integration.HighRange03.Cell1994.cell_error_numeric, `Section4Integration.HighRange03.Cell1994.main_gap_numeric, `Section4Integration.HighRange03.Cell1994.main_error_numeric, `Section4Integration.HighRange03.Cell1994.middle_numeric, `Section4Integration.HighRange03.Cell1994.middleCert_all, `Section4Integration.HighRange03.Cell1994.middleUnits_sum, `Section4Integration.HighRange03.Cell1995.original_cell1995_ordinary, `Section4Integration.HighRange03.Cell1995.cell_error_numeric, `Section4Integration.HighRange03.Cell1995.main_gap_numeric, `Section4Integration.HighRange03.Cell1995.main_error_numeric, `Section4Integration.HighRange03.Cell1995.middle_numeric, `Section4Integration.HighRange03.Cell1995.middleCert_all, `Section4Integration.HighRange03.Cell1995.middleUnits_sum, `Section4Integration.HighRange03.Cell1996.original_cell1996_ordinary, `Section4Integration.HighRange03.Cell1996.cell_error_numeric, `Section4Integration.HighRange03.Cell1996.main_gap_numeric, `Section4Integration.HighRange03.Cell1996.main_error_numeric, `Section4Integration.HighRange03.Cell1996.middle_numeric, `Section4Integration.HighRange03.Cell1996.middleCert_all, `Section4Integration.HighRange03.Cell1996.middleUnits_sum, `Section4Integration.HighRange03.Cell1997.original_cell1997_ordinary, `Section4Integration.HighRange03.Cell1997.cell_error_numeric, `Section4Integration.HighRange03.Cell1997.main_gap_numeric, `Section4Integration.HighRange03.Cell1997.main_error_numeric, `Section4Integration.HighRange03.Cell1997.middle_numeric, `Section4Integration.HighRange03.Cell1997.middleCert_all, `Section4Integration.HighRange03.Cell1997.middleUnits_sum, `Section4Integration.HighRange03.Cell1998.original_cell1998_ordinary, `Section4Integration.HighRange03.Cell1998.cell_error_numeric, `Section4Integration.HighRange03.Cell1998.main_gap_numeric, `Section4Integration.HighRange03.Cell1998.main_error_numeric, `Section4Integration.HighRange03.Cell1998.middle_numeric, `Section4Integration.HighRange03.Cell1998.middleCert_all, `Section4Integration.HighRange03.Cell1998.middleUnits_sum, `Section4Integration.HighRange03.Cell1999.original_cell1999_ordinary, `Section4Integration.HighRange03.Cell1999.cell_error_numeric, `Section4Integration.HighRange03.Cell1999.main_gap_numeric, `Section4Integration.HighRange03.Cell1999.main_error_numeric, `Section4Integration.HighRange03.Cell1999.middle_numeric, `Section4Integration.HighRange03.Cell1999.middleCert_all, `Section4Integration.HighRange03.Cell1999.middleUnits_sum, `Section4Integration.HighRange03.Cell2000.original_cell2000_ordinary, `Section4Integration.HighRange03.Cell2000.cell_error_numeric, `Section4Integration.HighRange03.Cell2000.main_gap_numeric, `Section4Integration.HighRange03.Cell2000.main_error_numeric, `Section4Integration.HighRange03.Cell2000.middle_numeric, `Section4Integration.HighRange03.Cell2000.middleCert_all, `Section4Integration.HighRange03.Cell2000.middleUnits_sum, `Section4Integration.HighRange03.Cell2001.original_cell2001_ordinary, `Section4Integration.HighRange03.Cell2001.cell_error_numeric, `Section4Integration.HighRange03.Cell2001.main_gap_numeric, `Section4Integration.HighRange03.Cell2001.main_error_numeric, `Section4Integration.HighRange03.Cell2001.middle_numeric, `Section4Integration.HighRange03.Cell2001.middleCert_all, `Section4Integration.HighRange03.Cell2001.middleUnits_sum, `Section4Integration.HighRange03.Cell2002.original_cell2002_ordinary, `Section4Integration.HighRange03.Cell2002.cell_error_numeric, `Section4Integration.HighRange03.Cell2002.main_gap_numeric, `Section4Integration.HighRange03.Cell2002.main_error_numeric, `Section4Integration.HighRange03.Cell2002.middle_numeric, `Section4Integration.HighRange03.Cell2002.middleCert_all, `Section4Integration.HighRange03.Cell2002.middleUnits_sum, `Section4Integration.HighRange03.Cell2003.original_cell2003_ordinary, `Section4Integration.HighRange03.Cell2003.cell_error_numeric, `Section4Integration.HighRange03.Cell2003.main_gap_numeric, `Section4Integration.HighRange03.Cell2003.main_error_numeric, `Section4Integration.HighRange03.Cell2003.middle_numeric, `Section4Integration.HighRange03.Cell2003.middleCert_all, `Section4Integration.HighRange03.Cell2003.middleUnits_sum, `Section4Integration.HighRange03.Cell2004.original_cell2004_ordinary, `Section4Integration.HighRange03.Cell2004.cell_error_numeric, `Section4Integration.HighRange03.Cell2004.main_gap_numeric, `Section4Integration.HighRange03.Cell2004.main_error_numeric, `Section4Integration.HighRange03.Cell2004.middle_numeric, `Section4Integration.HighRange03.Cell2004.middleCert_all, `Section4Integration.HighRange03.Cell2004.middleUnits_sum, `Section4Integration.HighRange03.Cell2005.original_cell2005_ordinary, `Section4Integration.HighRange03.Cell2005.cell_error_numeric, `Section4Integration.HighRange03.Cell2005.main_gap_numeric, `Section4Integration.HighRange03.Cell2005.main_error_numeric, `Section4Integration.HighRange03.Cell2005.middle_numeric, `Section4Integration.HighRange03.Cell2005.middleCert_all, `Section4Integration.HighRange03.Cell2005.middleUnits_sum, `Section4Integration.HighRange03.Cell2006.original_cell2006_ordinary, `Section4Integration.HighRange03.Cell2006.cell_error_numeric, `Section4Integration.HighRange03.Cell2006.main_gap_numeric, `Section4Integration.HighRange03.Cell2006.main_error_numeric, `Section4Integration.HighRange03.Cell2006.middle_numeric, `Section4Integration.HighRange03.Cell2006.middleCert_all, `Section4Integration.HighRange03.Cell2006.middleUnits_sum, `Section4Integration.HighRange03.Cell2007.original_cell2007_ordinary, `Section4Integration.HighRange03.Cell2007.cell_error_numeric, `Section4Integration.HighRange03.Cell2007.main_gap_numeric, `Section4Integration.HighRange03.Cell2007.main_error_numeric, `Section4Integration.HighRange03.Cell2007.middle_numeric, `Section4Integration.HighRange03.Cell2007.middleCert_all, `Section4Integration.HighRange03.Cell2007.middleUnits_sum, `Section4Integration.HighRange03.Cell2008.original_cell2008_ordinary, `Section4Integration.HighRange03.Cell2008.cell_error_numeric, `Section4Integration.HighRange03.Cell2008.main_gap_numeric, `Section4Integration.HighRange03.Cell2008.main_error_numeric, `Section4Integration.HighRange03.Cell2008.middle_numeric, `Section4Integration.HighRange03.Cell2008.middleCert_all, `Section4Integration.HighRange03.Cell2008.middleUnits_sum, `Section4Integration.HighRange03.Cell2009.original_cell2009_ordinary, `Section4Integration.HighRange03.Cell2009.cell_error_numeric, `Section4Integration.HighRange03.Cell2009.main_gap_numeric, `Section4Integration.HighRange03.Cell2009.main_error_numeric, `Section4Integration.HighRange03.Cell2009.middle_numeric, `Section4Integration.HighRange03.Cell2009.middleCert_all, `Section4Integration.HighRange03.Cell2009.middleUnits_sum, `Section4Integration.HighRange03.original_cells1994_2014_ordinary]
  for n in apis do
    unless owned.contains n do throwError "Missing required owned API {n}"
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do
      throwError "Unapproved transitive API axioms {n}: {deps}"
    logInfo m!"HIGH_RANGE_03_API_AXIOMS {n} {deps}"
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
  logInfo "HIGH_RANGE_03_CHECKED_GRH_BODY_DEPENDENCY"
  logInfo m!"HIGH_RANGE_03_BODY_GRAPH_CONSTANTS {seen.toArray.size}"
  logInfo m!"HIGH_RANGE_03_BODY_GRAPH_AXIOMS {axs}"
  logInfo m!"HIGH_RANGE_03_OWNED_DECLARATIONS {owned.size}"
  for n in env.header.moduleNames do logInfo m!"IMPORTED_MODULE {n}"
  unless env.header.modules.size == env.header.moduleData.size do
    throwError "Imported module/data length mismatch"
  let some pathsFile ← IO.getEnv "ACTUAL_IMPORT_PATH_TSV"
    | throwError "Missing selected import evidence path"
  let pathsHandle ← IO.FS.Handle.mk pathsFile .write
  for (imp, loaded) in env.header.modules.zip env.header.moduleData do
    let selected ← findOLean imp.module
    pathsHandle.putStrLn s!"{imp.module}\t{selected}"
  pathsHandle.flush
  logInfo m!"HIGH_RANGE_03_SELECTED_IMPORTS {env.header.modules.size}"
  logInfo "HIGH_RANGE_03_ALL_OWNED_TRANSITIVELY_AUDITED"

#check Section4Integration.HighRange03.Cell1994.original_cell1994_ordinary
#check Section4Integration.HighRange03.Cell1994.cell_error_numeric
#check Section4Integration.HighRange03.Cell1994.main_gap_numeric
#check Section4Integration.HighRange03.Cell1994.main_error_numeric
#check Section4Integration.HighRange03.Cell1994.middle_numeric
#check Section4Integration.HighRange03.Cell1994.middleCert_all
#check Section4Integration.HighRange03.Cell1994.middleUnits_sum
#check Section4Integration.HighRange03.Cell1995.original_cell1995_ordinary
#check Section4Integration.HighRange03.Cell1995.cell_error_numeric
#check Section4Integration.HighRange03.Cell1995.main_gap_numeric
#check Section4Integration.HighRange03.Cell1995.main_error_numeric
#check Section4Integration.HighRange03.Cell1995.middle_numeric
#check Section4Integration.HighRange03.Cell1995.middleCert_all
#check Section4Integration.HighRange03.Cell1995.middleUnits_sum
#check Section4Integration.HighRange03.Cell1996.original_cell1996_ordinary
#check Section4Integration.HighRange03.Cell1996.cell_error_numeric
#check Section4Integration.HighRange03.Cell1996.main_gap_numeric
#check Section4Integration.HighRange03.Cell1996.main_error_numeric
#check Section4Integration.HighRange03.Cell1996.middle_numeric
#check Section4Integration.HighRange03.Cell1996.middleCert_all
#check Section4Integration.HighRange03.Cell1996.middleUnits_sum
#check Section4Integration.HighRange03.Cell1997.original_cell1997_ordinary
#check Section4Integration.HighRange03.Cell1997.cell_error_numeric
#check Section4Integration.HighRange03.Cell1997.main_gap_numeric
#check Section4Integration.HighRange03.Cell1997.main_error_numeric
#check Section4Integration.HighRange03.Cell1997.middle_numeric
#check Section4Integration.HighRange03.Cell1997.middleCert_all
#check Section4Integration.HighRange03.Cell1997.middleUnits_sum
#check Section4Integration.HighRange03.Cell1998.original_cell1998_ordinary
#check Section4Integration.HighRange03.Cell1998.cell_error_numeric
#check Section4Integration.HighRange03.Cell1998.main_gap_numeric
#check Section4Integration.HighRange03.Cell1998.main_error_numeric
#check Section4Integration.HighRange03.Cell1998.middle_numeric
#check Section4Integration.HighRange03.Cell1998.middleCert_all
#check Section4Integration.HighRange03.Cell1998.middleUnits_sum
#check Section4Integration.HighRange03.Cell1999.original_cell1999_ordinary
#check Section4Integration.HighRange03.Cell1999.cell_error_numeric
#check Section4Integration.HighRange03.Cell1999.main_gap_numeric
#check Section4Integration.HighRange03.Cell1999.main_error_numeric
#check Section4Integration.HighRange03.Cell1999.middle_numeric
#check Section4Integration.HighRange03.Cell1999.middleCert_all
#check Section4Integration.HighRange03.Cell1999.middleUnits_sum
#check Section4Integration.HighRange03.Cell2000.original_cell2000_ordinary
#check Section4Integration.HighRange03.Cell2000.cell_error_numeric
#check Section4Integration.HighRange03.Cell2000.main_gap_numeric
#check Section4Integration.HighRange03.Cell2000.main_error_numeric
#check Section4Integration.HighRange03.Cell2000.middle_numeric
#check Section4Integration.HighRange03.Cell2000.middleCert_all
#check Section4Integration.HighRange03.Cell2000.middleUnits_sum
#check Section4Integration.HighRange03.Cell2001.original_cell2001_ordinary
#check Section4Integration.HighRange03.Cell2001.cell_error_numeric
#check Section4Integration.HighRange03.Cell2001.main_gap_numeric
#check Section4Integration.HighRange03.Cell2001.main_error_numeric
#check Section4Integration.HighRange03.Cell2001.middle_numeric
#check Section4Integration.HighRange03.Cell2001.middleCert_all
#check Section4Integration.HighRange03.Cell2001.middleUnits_sum
#check Section4Integration.HighRange03.Cell2002.original_cell2002_ordinary
#check Section4Integration.HighRange03.Cell2002.cell_error_numeric
#check Section4Integration.HighRange03.Cell2002.main_gap_numeric
#check Section4Integration.HighRange03.Cell2002.main_error_numeric
#check Section4Integration.HighRange03.Cell2002.middle_numeric
#check Section4Integration.HighRange03.Cell2002.middleCert_all
#check Section4Integration.HighRange03.Cell2002.middleUnits_sum
#check Section4Integration.HighRange03.Cell2003.original_cell2003_ordinary
#check Section4Integration.HighRange03.Cell2003.cell_error_numeric
#check Section4Integration.HighRange03.Cell2003.main_gap_numeric
#check Section4Integration.HighRange03.Cell2003.main_error_numeric
#check Section4Integration.HighRange03.Cell2003.middle_numeric
#check Section4Integration.HighRange03.Cell2003.middleCert_all
#check Section4Integration.HighRange03.Cell2003.middleUnits_sum
#check Section4Integration.HighRange03.Cell2004.original_cell2004_ordinary
#check Section4Integration.HighRange03.Cell2004.cell_error_numeric
#check Section4Integration.HighRange03.Cell2004.main_gap_numeric
#check Section4Integration.HighRange03.Cell2004.main_error_numeric
#check Section4Integration.HighRange03.Cell2004.middle_numeric
#check Section4Integration.HighRange03.Cell2004.middleCert_all
#check Section4Integration.HighRange03.Cell2004.middleUnits_sum
#check Section4Integration.HighRange03.Cell2005.original_cell2005_ordinary
#check Section4Integration.HighRange03.Cell2005.cell_error_numeric
#check Section4Integration.HighRange03.Cell2005.main_gap_numeric
#check Section4Integration.HighRange03.Cell2005.main_error_numeric
#check Section4Integration.HighRange03.Cell2005.middle_numeric
#check Section4Integration.HighRange03.Cell2005.middleCert_all
#check Section4Integration.HighRange03.Cell2005.middleUnits_sum
#check Section4Integration.HighRange03.Cell2006.original_cell2006_ordinary
#check Section4Integration.HighRange03.Cell2006.cell_error_numeric
#check Section4Integration.HighRange03.Cell2006.main_gap_numeric
#check Section4Integration.HighRange03.Cell2006.main_error_numeric
#check Section4Integration.HighRange03.Cell2006.middle_numeric
#check Section4Integration.HighRange03.Cell2006.middleCert_all
#check Section4Integration.HighRange03.Cell2006.middleUnits_sum
#check Section4Integration.HighRange03.Cell2007.original_cell2007_ordinary
#check Section4Integration.HighRange03.Cell2007.cell_error_numeric
#check Section4Integration.HighRange03.Cell2007.main_gap_numeric
#check Section4Integration.HighRange03.Cell2007.main_error_numeric
#check Section4Integration.HighRange03.Cell2007.middle_numeric
#check Section4Integration.HighRange03.Cell2007.middleCert_all
#check Section4Integration.HighRange03.Cell2007.middleUnits_sum
#check Section4Integration.HighRange03.Cell2008.original_cell2008_ordinary
#check Section4Integration.HighRange03.Cell2008.cell_error_numeric
#check Section4Integration.HighRange03.Cell2008.main_gap_numeric
#check Section4Integration.HighRange03.Cell2008.main_error_numeric
#check Section4Integration.HighRange03.Cell2008.middle_numeric
#check Section4Integration.HighRange03.Cell2008.middleCert_all
#check Section4Integration.HighRange03.Cell2008.middleUnits_sum
#check Section4Integration.HighRange03.Cell2009.original_cell2009_ordinary
#check Section4Integration.HighRange03.Cell2009.cell_error_numeric
#check Section4Integration.HighRange03.Cell2009.main_gap_numeric
#check Section4Integration.HighRange03.Cell2009.main_error_numeric
#check Section4Integration.HighRange03.Cell2009.middle_numeric
#check Section4Integration.HighRange03.Cell2009.middleCert_all
#check Section4Integration.HighRange03.Cell2009.middleUnits_sum
#check Section4Integration.HighRange03.original_cells1994_2014_ordinary

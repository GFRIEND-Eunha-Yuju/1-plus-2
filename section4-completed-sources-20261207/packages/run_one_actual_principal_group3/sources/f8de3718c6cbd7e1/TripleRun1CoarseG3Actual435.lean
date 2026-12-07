import TripleRun1AllMassTable435
import TripleRun1CoarseG3FullM28N512K001435
import TripleRun1CoarseG3FullM28N512K002435
import TripleRun1CoarseG3FullM28N512K003435
import TripleRun1CoarseG3FullM28N512K004435
import TripleRun1CoarseG3FullM28N512K005435
import TripleRun1CoarseG3FullM28N512K006435
import TripleRun1CoarseG3FullM28N512K007435
import TripleRun1CoarseG3FullM28N512K008435
import TripleRun1CoarseG3FullM28N512K009435
import TripleRun1CoarseG3FullM28N512K010435
import TripleRun1CoarseG3FullM28N512K011435
import TripleRun1CoarseG3FullM28N512K012435
import TripleRun1CoarseG3FullM28N512K013435
import TripleRun1CoarseG3FullM28N512K014435
import TripleRun1CoarseG3FullM28N512K015435
import TripleRun1CoarseG3FullM28N512K016435
import TripleRun1CoarseG3FullM28N512K017435
import TripleRun1CoarseG3FullM28N512K018435
import TripleRun1CoarseG3FullM28N512K019435
import TripleRun1CoarseG3FullM28N512K020435
import TripleRun1CoarseG3FullM28N512K021435
import TripleRun1CoarseG3FullM28N512K022435
import TripleRun1CoarseG3FullM28N512K023435
import TripleRun1CoarseG3FullM28N512K024435
import TripleRun1CoarseG3FullM28N512K025435
import TripleRun1CoarseG3FullM28N512K026435
import TripleRun1CoarseG3FullM28N512K027435
import TripleRun1CoarseG3FullM28N512K028435

/-! Original index1 group3. The same 112 retained mass bins are grouped into
28 already certified full-cell envelopes. This is an upper bound on the actual
groupPrincipal, with a shared divisor class. It covers all four log-quarters
for this group only; it does not assert the whole principal allowance. -/
namespace TripleRun1CoarseG3Actual435
noncomputable section
open Real Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1OwnedGroups Section4Integration.Run1GroupedCharacters
open TripleRun1QBins435 TripleRun1ColumnAbel435 TripleRun1MaskedAbel435
open TripleRun1UniformColumn435
open scoped BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem source_logLeft : logLeft 1 = (345/8:ℚ) := by decide +kernel
private theorem source_logRight : logRight 1 = (173/4:ℚ) := by decide +kernel

private theorem edge000 : qEdge 1 3 112 0 = (689/64:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 0 = (689/64:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge004 : qEdge 1 3 112 4 = (19363/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 4 = (19363/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge008 : qEdge 1 3 112 8 = (9717/896:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 8 = (9717/896:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge012 : qEdge 1 3 112 12 = (19505/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 12 = (19505/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge016 : qEdge 1 3 112 16 = (2447/224:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 16 = (2447/224:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge020 : qEdge 1 3 112 20 = (19647/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 20 = (19647/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge024 : qEdge 1 3 112 24 = (9859/896:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 24 = (9859/896:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge028 : qEdge 1 3 112 28 = (2827/256:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 28 = (2827/256:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge032 : qEdge 1 3 112 32 = (4965/448:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 32 = (4965/448:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge036 : qEdge 1 3 112 36 = (19931/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 36 = (19931/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge040 : qEdge 1 3 112 40 = (10001/896:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 40 = (10001/896:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge044 : qEdge 1 3 112 44 = (20073/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 44 = (20073/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge048 : qEdge 1 3 112 48 = (1259/112:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 48 = (1259/112:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge052 : qEdge 1 3 112 52 = (20215/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 52 = (20215/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge056 : qEdge 1 3 112 56 = (1449/128:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 56 = (1449/128:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge060 : qEdge 1 3 112 60 = (20357/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 60 = (20357/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge064 : qEdge 1 3 112 64 = (5107/448:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 64 = (5107/448:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge068 : qEdge 1 3 112 68 = (20499/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 68 = (20499/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge072 : qEdge 1 3 112 72 = (10285/896:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 72 = (10285/896:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge076 : qEdge 1 3 112 76 = (20641/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 76 = (20641/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge080 : qEdge 1 3 112 80 = (2589/224:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 80 = (2589/224:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge084 : qEdge 1 3 112 84 = (2969/256:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 84 = (2969/256:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge088 : qEdge 1 3 112 88 = (10427/896:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 88 = (10427/896:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge092 : qEdge 1 3 112 92 = (20925/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 92 = (20925/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge096 : qEdge 1 3 112 96 = (5249/448:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 96 = (5249/448:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge100 : qEdge 1 3 112 100 = (21067/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 100 = (21067/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge104 : qEdge 1 3 112 104 = (10569/896:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 104 = (10569/896:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge108 : qEdge 1 3 112 108 = (21209/1792:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 108 = (21209/1792:ℚ) := by decide +kernel
  rw [h]
  norm_num

private theorem edge112 : qEdge 1 3 112 112 = (95/8:ℝ) := by
  rw [← qEdgeQ_cast]
  have h : qEdgeQ 1 3 112 112 = (95/8:ℚ) := by decide +kernel
  rw [h]
  norm_num

def columnCap (k : ℕ) : ℚ :=
  if k ≤ 4 then TripleRun1CoarseG3FullM28N512K001435.columnUpper else
  if k ≤ 8 then TripleRun1CoarseG3FullM28N512K002435.columnUpper else
  if k ≤ 12 then TripleRun1CoarseG3FullM28N512K003435.columnUpper else
  if k ≤ 16 then TripleRun1CoarseG3FullM28N512K004435.columnUpper else
  if k ≤ 20 then TripleRun1CoarseG3FullM28N512K005435.columnUpper else
  if k ≤ 24 then TripleRun1CoarseG3FullM28N512K006435.columnUpper else
  if k ≤ 28 then TripleRun1CoarseG3FullM28N512K007435.columnUpper else
  if k ≤ 32 then TripleRun1CoarseG3FullM28N512K008435.columnUpper else
  if k ≤ 36 then TripleRun1CoarseG3FullM28N512K009435.columnUpper else
  if k ≤ 40 then TripleRun1CoarseG3FullM28N512K010435.columnUpper else
  if k ≤ 44 then TripleRun1CoarseG3FullM28N512K011435.columnUpper else
  if k ≤ 48 then TripleRun1CoarseG3FullM28N512K012435.columnUpper else
  if k ≤ 52 then TripleRun1CoarseG3FullM28N512K013435.columnUpper else
  if k ≤ 56 then TripleRun1CoarseG3FullM28N512K014435.columnUpper else
  if k ≤ 60 then TripleRun1CoarseG3FullM28N512K015435.columnUpper else
  if k ≤ 64 then TripleRun1CoarseG3FullM28N512K016435.columnUpper else
  if k ≤ 68 then TripleRun1CoarseG3FullM28N512K017435.columnUpper else
  if k ≤ 72 then TripleRun1CoarseG3FullM28N512K018435.columnUpper else
  if k ≤ 76 then TripleRun1CoarseG3FullM28N512K019435.columnUpper else
  if k ≤ 80 then TripleRun1CoarseG3FullM28N512K020435.columnUpper else
  if k ≤ 84 then TripleRun1CoarseG3FullM28N512K021435.columnUpper else
  if k ≤ 88 then TripleRun1CoarseG3FullM28N512K022435.columnUpper else
  if k ≤ 92 then TripleRun1CoarseG3FullM28N512K023435.columnUpper else
  if k ≤ 96 then TripleRun1CoarseG3FullM28N512K024435.columnUpper else
  if k ≤ 100 then TripleRun1CoarseG3FullM28N512K025435.columnUpper else
  if k ≤ 104 then TripleRun1CoarseG3FullM28N512K026435.columnUpper else
  if k ≤ 108 then TripleRun1CoarseG3FullM28N512K027435.columnUpper else
  TripleRun1CoarseG3FullM28N512K028435.columnUpper

theorem columnCap_nonneg (k : ℕ) : 0 ≤ columnCap k := by
  by_cases h004 : k ≤ 4
  · simpa only [columnCap, if_pos h004] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K001435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K001435.columnUpper])
  by_cases h008 : k ≤ 8
  · simpa only [columnCap, if_neg h004, if_pos h008] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K002435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K002435.columnUpper])
  by_cases h012 : k ≤ 12
  · simpa only [columnCap, if_neg h004, if_neg h008, if_pos h012] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K003435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K003435.columnUpper])
  by_cases h016 : k ≤ 16
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_pos h016] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K004435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K004435.columnUpper])
  by_cases h020 : k ≤ 20
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_pos h020] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K005435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K005435.columnUpper])
  by_cases h024 : k ≤ 24
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_pos h024] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K006435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K006435.columnUpper])
  by_cases h028 : k ≤ 28
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_pos h028] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K007435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K007435.columnUpper])
  by_cases h032 : k ≤ 32
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_pos h032] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K008435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K008435.columnUpper])
  by_cases h036 : k ≤ 36
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_pos h036] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K009435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K009435.columnUpper])
  by_cases h040 : k ≤ 40
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_pos h040] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K010435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K010435.columnUpper])
  by_cases h044 : k ≤ 44
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_pos h044] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K011435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K011435.columnUpper])
  by_cases h048 : k ≤ 48
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_pos h048] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K012435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K012435.columnUpper])
  by_cases h052 : k ≤ 52
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_pos h052] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K013435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K013435.columnUpper])
  by_cases h056 : k ≤ 56
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_pos h056] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K014435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K014435.columnUpper])
  by_cases h060 : k ≤ 60
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_pos h060] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K015435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K015435.columnUpper])
  by_cases h064 : k ≤ 64
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_pos h064] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K016435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K016435.columnUpper])
  by_cases h068 : k ≤ 68
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_pos h068] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K017435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K017435.columnUpper])
  by_cases h072 : k ≤ 72
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_pos h072] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K018435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K018435.columnUpper])
  by_cases h076 : k ≤ 76
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_pos h076] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K019435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K019435.columnUpper])
  by_cases h080 : k ≤ 80
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_pos h080] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K020435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K020435.columnUpper])
  by_cases h084 : k ≤ 84
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_pos h084] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K021435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K021435.columnUpper])
  by_cases h088 : k ≤ 88
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_pos h088] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K022435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K022435.columnUpper])
  by_cases h092 : k ≤ 92
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_pos h092] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K023435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K023435.columnUpper])
  by_cases h096 : k ≤ 96
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_neg h092, if_pos h096] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K024435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K024435.columnUpper])
  by_cases h100 : k ≤ 100
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_neg h092, if_neg h096, if_pos h100] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K025435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K025435.columnUpper])
  by_cases h104 : k ≤ 104
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_neg h092, if_neg h096, if_neg h100, if_pos h104] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K026435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K026435.columnUpper])
  by_cases h108 : k ≤ 108
  · simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_neg h092, if_neg h096, if_neg h100, if_neg h104, if_pos h108] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K027435.columnUpper by
      norm_num [TripleRun1CoarseG3FullM28N512K027435.columnUpper])
  simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_neg h092, if_neg h096, if_neg h100, if_neg h104, if_neg h108] using (show (0:ℚ) ≤ TripleRun1CoarseG3FullM28N512K028435.columnUpper by
    norm_num [TripleRun1CoarseG3FullM28N512K028435.columnUpper])

theorem actual_column_le {N q k : ℕ} (hN : 0 < N)
    (ha : (345/8:ℝ) ≤ log (N:ℝ)) (hb : log (N:ℝ) ≤ 173/4)
    (hk : k ∈ Finset.Icc 1 112) (hq : q ∈ qBin N 1 3 112 k) :
    actualColumn N 1 3 q ≤ (columnCap k:ℝ) / (q:ℝ) := by
  have h := mem_qBin.mp hq
  have hp := (mem_ownedQ.mp h.1).1.pos
  obtain ⟨hklo,hkhi⟩ := Finset.mem_Icc.mp hk

  by_cases h004 : k ≤ 4
  ·
    have hl : (689/64:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 0 := edge000.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (19363/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 4 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge004
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (689/64:ℝ) (19363/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K001435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K001435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_pos h004] using hh

  by_cases h008 : k ≤ 8
  ·
    have hl : (19363/1792:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 4 := edge004.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (9717/896:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 8 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge008
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (19363/1792:ℝ) (9717/896:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K002435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K002435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_pos h008] using hh

  by_cases h012 : k ≤ 12
  ·
    have hl : (9717/896:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 8 := edge008.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (19505/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 12 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge012
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (9717/896:ℝ) (19505/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K003435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K003435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_pos h012] using hh

  by_cases h016 : k ≤ 16
  ·
    have hl : (19505/1792:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 12 := edge012.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (2447/224:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 16 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge016
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (19505/1792:ℝ) (2447/224:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K004435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K004435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_pos h016] using hh

  by_cases h020 : k ≤ 20
  ·
    have hl : (2447/224:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 16 := edge016.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (19647/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 20 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge020
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (2447/224:ℝ) (19647/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K005435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K005435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_pos h020] using hh

  by_cases h024 : k ≤ 24
  ·
    have hl : (19647/1792:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 20 := edge020.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (9859/896:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 24 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge024
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (19647/1792:ℝ) (9859/896:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K006435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K006435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_pos h024] using hh

  by_cases h028 : k ≤ 28
  ·
    have hl : (9859/896:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 24 := edge024.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (2827/256:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 28 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge028
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (9859/896:ℝ) (2827/256:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K007435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K007435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_pos h028] using hh

  by_cases h032 : k ≤ 32
  ·
    have hl : (2827/256:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 28 := edge028.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (4965/448:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 32 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge032
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (2827/256:ℝ) (4965/448:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K008435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K008435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_pos h032] using hh

  by_cases h036 : k ≤ 36
  ·
    have hl : (4965/448:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 32 := edge032.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (19931/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 36 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge036
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (4965/448:ℝ) (19931/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K009435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K009435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_pos h036] using hh

  by_cases h040 : k ≤ 40
  ·
    have hl : (19931/1792:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 36 := edge036.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (10001/896:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 40 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge040
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (19931/1792:ℝ) (10001/896:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K010435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K010435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_pos h040] using hh

  by_cases h044 : k ≤ 44
  ·
    have hl : (10001/896:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 40 := edge040.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (20073/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 44 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge044
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (10001/896:ℝ) (20073/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K011435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K011435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_pos h044] using hh

  by_cases h048 : k ≤ 48
  ·
    have hl : (20073/1792:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 44 := edge044.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (1259/112:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 48 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge048
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (20073/1792:ℝ) (1259/112:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K012435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K012435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_pos h048] using hh

  by_cases h052 : k ≤ 52
  ·
    have hl : (1259/112:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 48 := edge048.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (20215/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 52 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge052
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (1259/112:ℝ) (20215/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K013435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K013435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_pos h052] using hh

  by_cases h056 : k ≤ 56
  ·
    have hl : (20215/1792:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 52 := edge052.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (1449/128:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 56 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge056
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (20215/1792:ℝ) (1449/128:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K014435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K014435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_pos h056] using hh

  by_cases h060 : k ≤ 60
  ·
    have hl : (1449/128:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 56 := edge056.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (20357/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 60 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge060
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (1449/128:ℝ) (20357/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K015435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K015435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_pos h060] using hh

  by_cases h064 : k ≤ 64
  ·
    have hl : (20357/1792:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 60 := edge060.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (5107/448:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 64 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge064
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (20357/1792:ℝ) (5107/448:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K016435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K016435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_pos h064] using hh

  by_cases h068 : k ≤ 68
  ·
    have hl : (5107/448:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 64 := edge064.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (20499/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 68 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge068
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (5107/448:ℝ) (20499/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K017435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K017435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_pos h068] using hh

  by_cases h072 : k ≤ 72
  ·
    have hl : (20499/1792:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 68 := edge068.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (10285/896:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 72 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge072
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (20499/1792:ℝ) (10285/896:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K018435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K018435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_pos h072] using hh

  by_cases h076 : k ≤ 76
  ·
    have hl : (10285/896:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 72 := edge072.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (20641/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 76 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge076
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (10285/896:ℝ) (20641/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K019435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K019435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_pos h076] using hh

  by_cases h080 : k ≤ 80
  ·
    have hl : (20641/1792:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 76 := edge076.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (2589/224:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 80 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge080
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (20641/1792:ℝ) (2589/224:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K020435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K020435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_pos h080] using hh

  by_cases h084 : k ≤ 84
  ·
    have hl : (2589/224:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 80 := edge080.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (2969/256:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 84 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge084
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (2589/224:ℝ) (2969/256:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K021435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K021435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_pos h084] using hh

  by_cases h088 : k ≤ 88
  ·
    have hl : (2969/256:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 84 := edge084.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (10427/896:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 88 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge088
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (2969/256:ℝ) (10427/896:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K022435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K022435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_pos h088] using hh

  by_cases h092 : k ≤ 92
  ·
    have hl : (10427/896:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 88 := edge088.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (20925/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 92 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge092
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (10427/896:ℝ) (20925/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K023435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K023435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_pos h092] using hh

  by_cases h096 : k ≤ 96
  ·
    have hl : (20925/1792:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 92 := edge092.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (5249/448:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 96 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge096
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (20925/1792:ℝ) (5249/448:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K024435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K024435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_neg h092, if_pos h096] using hh

  by_cases h100 : k ≤ 100
  ·
    have hl : (5249/448:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 96 := edge096.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (21067/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 100 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge100
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (5249/448:ℝ) (21067/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K025435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K025435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_neg h092, if_neg h096, if_pos h100] using hh

  by_cases h104 : k ≤ 104
  ·
    have hl : (21067/1792:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 100 := edge100.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (10569/896:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 104 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge104
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (21067/1792:ℝ) (10569/896:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K026435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K026435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_neg h092, if_neg h096, if_neg h100, if_pos h104] using hh

  by_cases h108 : k ≤ 108
  ·
    have hl : (10569/896:ℝ) ≤ log (q:ℝ) := by
      calc
        _ = qEdge 1 3 112 104 := edge104.symm
        _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
        _ ≤ log (q:ℝ) := h.2.1.le
    have hu : log (q:ℝ) ≤ (21209/1792:ℝ) := by
      calc
        _ ≤ qEdge 1 3 112 k := h.2.2
        _ ≤ qEdge 1 3 112 108 := qEdge_mono 1 3 112 (by omega)
        _ = _ := edge108
    have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (10569/896:ℝ) (21209/1792:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K027435.columnUpper:ℝ) := by
      convert TripleRun1CoarseG3FullM28N512K027435.column_upper using 1 <;> norm_num
    have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
      (by norm_num) ha hb hl hu).trans
      (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
    simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_neg h092, if_neg h096, if_neg h100, if_neg h104, if_pos h108] using hh

  have hl : (21209/1792:ℝ) ≤ log (q:ℝ) := by
    calc
      _ = qEdge 1 3 112 108 := edge108.symm
      _ ≤ qEdge 1 3 112 (k-1) := qEdge_mono 1 3 112 (by omega)
      _ ≤ log (q:ℝ) := h.2.1.le
  have hu : log (q:ℝ) ≤ (95/8:ℝ) := by
    calc
      _ ≤ qEdge 1 3 112 k := h.2.2
      _ ≤ qEdge 1 3 112 112 := qEdge_mono 1 3 112 (by omega)
      _ = _ := edge112
  have hcert : maskedAbel 1 3 (345/8:ℝ) (173/4:ℝ) (21209/1792:ℝ) (95/8:ℝ) 512 ≤ (TripleRun1CoarseG3FullM28N512K028435.columnUpper:ℝ) := by
    convert TripleRun1CoarseG3FullM28N512K028435.column_upper using 1 <;> norm_num
  have hh := (actual_column_le_maskedAbel 1 3 (n:=512) hN hp
    (by norm_num) ha hb hl hu).trans
    (div_le_div_of_nonneg_right hcert (Nat.cast_nonneg q))
  simpa only [columnCap, if_neg h004, if_neg h008, if_neg h012, if_neg h016, if_neg h020, if_neg h024, if_neg h028, if_neg h032, if_neg h036, if_neg h040, if_neg h044, if_neg h048, if_neg h052, if_neg h056, if_neg h060, if_neg h064, if_neg h068, if_neg h072, if_neg h076, if_neg h080, if_neg h084, if_neg h088, if_neg h092, if_neg h096, if_neg h100, if_neg h104, if_neg h108] using hh

def retainedEnvelope (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 112, (columnCap k:ℝ) * retainedQMass N 1 3 112 k

def caseMassCap (d : Bool) : ℚ :=
  ∑ k ∈ Finset.Icc 1 112,
    columnCap k * TripleRun1AllMassTable435.massTable d 3 k

def caseCap (d : Bool) : ℚ := (519/8) * caseMassCap d

def fullCellCap : ℚ := 17034409001233662010192156881642246683631/4000000000000000000000000000000000000000000

theorem caseCap_exact (d : Bool) : caseCap d = fullCellCap := by
  cases d <;> decide +kernel

theorem retainedEnvelope_nonneg (N : ℕ) : 0 ≤ retainedEnvelope N := by
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg (by exact_mod_cast columnCap_nonneg k)
  apply Finset.sum_nonneg
  intro q _
  exact div_nonneg (le_max_left _ _) (Nat.cast_nonneg q)

theorem retainedEnvelope_ratio_le {N : ℕ} (d : Bool)
    (hd : d = true ↔ 67 ∣ N) :
    retainedEnvelope N / eulerProduct N (paperZ (cell 1)) ≤ (caseMassCap d:ℝ) := by
  unfold retainedEnvelope caseMassCap
  rw [Finset.sum_div]
  push_cast
  apply Finset.sum_le_sum
  intro k hk
  have h := mul_le_mul_of_nonneg_left
    (TripleRun1AllMassTable435.retained_bin_ratio_le d 3 k hd hk)
    (by exact_mod_cast columnCap_nonneg k : (0:ℝ) ≤ (columnCap k:ℝ))
  simpa only [mul_div_assoc] using h

theorem groupPrincipal_div_le {N : ℕ} (hN : 0 < N)
    (ha : (345/8:ℝ) ≤ log (N:ℝ)) (hb : log (N:ℝ) ≤ 173/4) :
    groupPrincipal N 1 3 / (N:ℝ) ≤ retainedEnvelope N / 4 := by
  have hr : log (N:ℝ) ≤ (logRight 1:ℝ) := by simpa [source_logRight] using hb
  rw [groupPrincipal_div_eq_qbins 1 3 hN (by norm_num : 0 < 112) hr]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro k hk
  unfold retainedQMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  calc
    coefficient N 1 3 q * actualColumn N 1 3 q ≤
        max 0 (coefficient N 1 3 q) * actualColumn N 1 3 q :=
      mul_le_mul_of_nonneg_right (le_max_right 0 _) (actualColumn_nonneg N 1 3 q)
    _ ≤ max 0 (coefficient N 1 3 q) * ((columnCap k:ℝ) / (q:ℝ)) :=
      mul_le_mul_of_nonneg_left (actual_column_le hN ha hb hk hq) (le_max_left 0 _)
    _ = _ := by ring

/-- An actual full-cell group bound. No budget, unknown weight or numerical
inequality is an input. The same d is retained for assembling the other groups. -/
theorem normalized_group_principal_le_case {N : ℕ} (d : Bool)
    (hd : d = true ↔ 67 ∣ N) (hc : InCell (cell 1) N) :
    (log (N:ℝ) / TripleRun1FiveGroupPrincipal435.sourceMass N) *
      groupPrincipal N 1 3 ≤ (caseCap d:ℝ) := by
  have hw := (cell_contains_iff 1 N).mp hc
  have ha : (345/8:ℝ) ≤ log (N:ℝ) := by simpa [source_logLeft] using hw.1
  have hb : log (N:ℝ) ≤ (173/4:ℝ) := by simpa [source_logRight] using hw.2
  have hN : 0 < N := by
    by_contra! hn
    have hz : N = 0 := by omega
    subst N
    norm_num at ha
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hE := eulerProduct_pos N (paperZ (cell 1))
  have hl := Real.log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (groupPrincipal_div_le hN ha hb)
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hl) hE.le)
  have hnorm : (log (N:ℝ) / TripleRun1FiveGroupPrincipal435.sourceMass N) *
      groupPrincipal N 1 3 ≤
      (3/2:ℝ) * log (N:ℝ) * (retainedEnvelope N / eulerProduct N (paperZ (cell 1))) := by
    rw [TripleRun1FiveGroupPrincipal435.sourceMass_eq]
    convert h using 1 <;> field_simp <;> ring
  have hr : 0 ≤ retainedEnvelope N / eulerProduct N (paperZ (cell 1)) :=
    div_nonneg (retainedEnvelope_nonneg N) hE.le
  calc
    _ ≤ (3/2:ℝ) * log (N:ℝ) * (retainedEnvelope N / eulerProduct N (paperZ (cell 1))) := hnorm
    _ ≤ (519/8:ℝ) * (retainedEnvelope N / eulerProduct N (paperZ (cell 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) hr
    _ ≤ (519/8:ℝ) * (caseMassCap d:ℝ) :=
      mul_le_mul_of_nonneg_left (retainedEnvelope_ratio_le d hd) (by norm_num)
    _ = _ := by simp [caseCap]

theorem normalized_group_principal_le {N : ℕ} (hc : InCell (cell 1) N) :
    (log (N:ℝ) / TripleRun1FiveGroupPrincipal435.sourceMass N) *
      groupPrincipal N 1 3 ≤ (fullCellCap:ℝ) := by
  by_cases h67 : 67 ∣ N
  · simpa only [caseCap_exact] using normalized_group_principal_le_case true (by simp [h67]) hc
  · simpa only [caseCap_exact] using normalized_group_principal_le_case false (by simp [h67]) hc

end
end TripleRun1CoarseG3Actual435

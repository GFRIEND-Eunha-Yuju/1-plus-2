import PrincipalCell2G3ColumnData
import Mathlib.Tactic.IntervalCases
namespace PrincipalCell2G3Column.Block0128

open TripleRun1ThinKernel435
open Section4.IntervalArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def gapCache : ExpCache := #[
 ((-3207/204800:ℚ), ⟨984462787787603545818109,984462787886050132920089⟩),
 ((-3207/102400:ℚ), ⟨969166980538540133154674,969166980635457438269157⟩),
 ((-3207/3200:ℚ), ⟨367075584432728736336507,367075584432736093924585⟩),
 ((-527/160:ℚ), ⟨37114409074986453723517,37114409074988898629414⟩),
 ((-3207/800:ℚ), ⟨18156076153465295011508,18156076153466750678245⟩),
 ((-3809/640:ℚ), ⟨2601772071899739128090,2601772071900048822564⟩),
 ((-2921/400:ℚ), ⟨673852037556317427549,673852037556415844263⟩),
 ((-1563769/204800:ℚ), ⟨482953191797548966472,482953191845918038170⟩)
]

private def expCache : ExpCache := #[
 ((3207/102400:ℚ), ⟨1031813939166939176411016,1031813939270121216624827⟩),
 ((0/1:ℚ), ⟨999999999899999373635763,1000000000100000626369209⟩),
 ((-3207/204800:ℚ), ⟨984462787689156650407065,984462787984497028345872⟩),
 ((-6121/800:ℚ), ⟨475449445520390999264,475449445710644128633⟩),
 ((-27691/3200:ℚ), ⟨174525883082614347715,174525883152455124530⟩),
 ((-2921/200:ℚ), ⟨454076568427985161,454076568609748994⟩),
 ((-14891/800:ℚ), ⟨8244248755882693,8244248759183473⟩),
 ((-8763/400:ℚ), ⟨305980420841778,305980420964306⟩),
 ((-2921/100:ℚ), ⟨206185530036,206185530120⟩),
 ((-2921/80:ℚ), ⟨138938539,138938540⟩),
 ((-8763/200:ℚ), ⟨93624,93625⟩),
 ((-20447/400:ℚ), ⟨63,64⟩)
]

private theorem gap_checked : DirectCheck gapCache := by decide +kernel
run_cmd Lean.logInfo "GAPS_CHECKED"
private theorem seed_checked : SeedCheck expCache := by decide +kernel
private theorem chain_checked : ChainCheck expCache gapCache := by decide +kernel
run_cmd Lean.logInfo "CHAIN_CHECKED"

private theorem row0128 : Covers (boundaryTable 128) (cachedGrid expCache (term (245/16:ℚ) (1107/64:ℚ) (347/8:ℚ) (173/4:ℚ) (347/8:ℚ) (689/64:ℚ) (95/8:ℚ) 128 128)) := by decide +kernel

theorem rows (k : ℕ) (h : k ∈ Finset.Icc 128 128) :
 ∃ cache gaps : ExpCache, DirectCheck gaps ∧ SeedCheck cache ∧ ChainCheck cache gaps ∧
   Covers (boundaryTable k) (cachedGrid cache (term (245/16:ℚ) (1107/64:ℚ) (347/8:ℚ) (173/4:ℚ) (347/8:ℚ) (689/64:ℚ) (95/8:ℚ) 128 k)) := by
 refine ⟨expCache, gapCache, gap_checked, seed_checked, chain_checked, ?_⟩
 obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
 interval_cases k
 · exact row0128

end PrincipalCell2G3Column.Block0128

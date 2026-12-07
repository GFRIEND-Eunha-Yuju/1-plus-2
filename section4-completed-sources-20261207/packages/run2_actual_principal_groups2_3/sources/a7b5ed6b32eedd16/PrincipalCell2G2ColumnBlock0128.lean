import PrincipalCell2G2ColumnData
import Mathlib.Tactic.IntervalCases
namespace PrincipalCell2G2Column.Block0128

open TripleRun1ThinKernel435
open Section4.IntervalArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def gapCache : ExpCache := #[
 ((-6257/204800:ℚ), ⟨969910230251344535516524,969910230348336151200377⟩),
 ((-6257/102400:ℚ), ⟨940725854840288758046649,940725854934362493177483⟩),
 ((-83/160:ℚ), ⟨595264163317918347595219,595264163317924523502437⟩),
 ((-6257/3200:ℚ), ⟨141520244706769580817041,141520244706775115186257⟩),
 ((-3199/640:ℚ), ⟨6748483270589369543411,6748483270590044183655⟩),
 ((-5427/800:ℚ), ⟨1132021846906357096252,1132021846906510682834⟩),
 ((-2921/400:ℚ), ⟨673852037556317427549,673852037556415844263⟩),
 ((-1560719/204800:ℚ), ⟨490199433657615167477,490199433706709824187⟩)
]

private def expCache : ExpCache := #[
 ((6257/102400:ℚ), ⟨1063008946500968932099253,1063008946607271125824892⟩),
 ((0/1:ℚ), ⟨999999999899998777924313,1000000000100001222073103⟩),
 ((-6257/204800:ℚ), ⟨969910230154352327187678,969910230445328359536416⟩),
 ((-6121/800:ℚ), ⟨475449445520390691710,475449445710644387779⟩),
 ((-30741/3200:ℚ), ⟨67285721875743602976,67285721902670983914⟩),
 ((-2921/200:ℚ), ⟨454076568427984878,454076568609749253⟩),
 ((-8763/400:ℚ), ⟨305980420841778,305980420964306⟩),
 ((-17941/800:ℚ), ⟨182139179204045,182139179276984⟩),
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

private theorem row0128 : Covers (boundaryTable 128) (cachedGrid expCache (term (245/16:ℚ) (1229/64:ℚ) (347/8:ℚ) (173/4:ℚ) (347/8:ℚ) (567/64:ℚ) (689/64:ℚ) 128 128)) := by decide +kernel

theorem rows (k : ℕ) (h : k ∈ Finset.Icc 128 128) :
 ∃ cache gaps : ExpCache, DirectCheck gaps ∧ SeedCheck cache ∧ ChainCheck cache gaps ∧
   Covers (boundaryTable k) (cachedGrid cache (term (245/16:ℚ) (1229/64:ℚ) (347/8:ℚ) (173/4:ℚ) (347/8:ℚ) (567/64:ℚ) (689/64:ℚ) 128 k)) := by
 refine ⟨expCache, gapCache, gap_checked, seed_checked, chain_checked, ?_⟩
 obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
 interval_cases k
 · exact row0128

end PrincipalCell2G2Column.Block0128

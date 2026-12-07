import Ordinary69.Prefix64ActualWindow
import Tail65Structural06Main

/-! Source-only bridge. Compilation and per-root audits remain required.
The split is the exact original (exp(11/2), exp(81/4)] prime window.
No numerical inequality is introduced as an input hypothesis. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
namespace Ordinary69.Prefix64MiddleClosure02
open Section4 Section4.OrdinaryLowerParametric
open scoped BigOperators Classical
noncomputable section

/-- The exact fixed sum of the existing prefix and tail bounds. -/
def middleBound : ℝ := (1206876146853145784069169354572865237500443364228207286391692462546862386438067/1910106766935150000000000000000000000000000000000000000000000000000000000000000:ℝ) + 163691/1000000

/-- Adjacent prime windows combine by an existing finite-sum identity. -/
theorem actual_full_window_upper {N : ℕ}
    (hlo : 233/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    PrimePsi.sourceWindow (HybridSource.summand N) (11/2) (81/4) ≤
      middleBound := by
  rw [PrimePsi.source_window_split (HybridSource.summand N)
    (by norm_num : (11/2:ℝ) ≤ 17) (by norm_num : (17:ℝ) ≤ 81/4)]
  change _ ≤ (1206876146853145784069169354572865237500443364228207286391692462546862386438067/1910106766935150000000000000000000000000000000000000000000000000000000000000000:ℝ) + 163691/1000000
  apply add_le_add
  · simpa only [PrimePsi.sourceWindow] using
      (Prefix64ActualWindow.actual_prefix_upper hlo hhi)
  · change @LE.le ℝ Real.instLE
      (PrimePsi.sourceWindow
        (fun p => Section4Integration.OrdinaryProgressions.siftedA true N
          (Real.exp (11/2)) p /
          (2 * normalizingMass true N (Real.exp (11/2))))
        17 (81/4)) (163691/1000000 : ℝ)
    exact Tail65.actual_half_normalized_tail_le hlo hhi

/-- The original middle debit, normalized by its original Euler mass. -/
theorem actual_middle_upper {N : ℕ}
    (hlo : 233/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    middleDebit true N (Real.exp (11/2)) (Real.exp (81/4)) /
      normalizingMass true N (Real.exp (11/2)) ≤ middleBound := by
  exact (HybridSource.actual_middle_le_window hlo).trans
    (actual_full_window_upper hlo hhi)

end
end Ordinary69.Prefix64MiddleClosure02

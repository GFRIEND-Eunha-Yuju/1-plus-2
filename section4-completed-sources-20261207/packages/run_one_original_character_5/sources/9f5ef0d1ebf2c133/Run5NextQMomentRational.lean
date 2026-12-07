import Section4Integration.Run67QBaseRational
import Section4Integration.Run1Q0ConductorRational
import Section4Integration.Run5NextParameterBridge

/-! Concrete original paperCell 5: exact reuse of the accepted Q moment
certificates through source-equal cut endpoints. No new prime moment enumeration. -/
namespace Section4Integration.Run5NextQMomentRational
open Section4 Section4.RosserArithmetic
open Run1OwnedGroups Run1FiniteMeans Run5NextParameterBridge
open FirstCellConductorProducts FirstCellCharacterAverage
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem ownedQ_eq_index6 (N : ℕ) (i : Fin 1) (j : Fin 5) : ownedQ N (sourceIndex i) j = ownedQ N 6 j := by
  simp only [ownedQ, (q_cuts_eq_index6 i j).1,
    (q_cuts_eq_index6 i j).2]

def qVariance (j : Fin 5) (ds : List ℕ) : ℚ :=
  let D := Run67QBaseRational.diagonalUpper j
  let C := Run67QBaseRational.companionUpper j
  let S := Run67QBaseRational.spanUpper j
  (phi ds:ℚ) * min (D+C/(ds.prod:ℚ))
    (D*((primitiveCount ds:ℚ)/(phi ds:ℚ)) + min (D*S/2) C *
      ((spacingNumerator ds:ℚ)/((ds.prod:ℚ)*(phi ds:ℚ))))

theorem qVariance_nonneg (j : Fin 5) (ds : List ℕ) : 0 ≤ qVariance j ds := by
  have hh : 0 ≤ Run67QBaseRational.diagonalUpper j ∧
      0 ≤ Run67QBaseRational.companionUpper j ∧
      0 ≤ Run67QBaseRational.spanUpper j := by
    revert j; decide +kernel
  obtain ⟨hD, hC, hS⟩ := hh
  unfold qVariance
  positivity

theorem actual_q_variance_le (N : ℕ) (i : Fin 1) (j : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (ds : List ℕ) (hn : ds.Nodup) (hp : PrimeTable ds) :
    variance (qWindow N (sourceIndex i) j Q hQ) ds.prod ≤ (qVariance j ds:ℝ) := by
  have hQ1 : Q ⊆ ownedQ N 6 j := by simpa only [ownedQ_eq_index6 N i j] using hQ
  have h := Run67QBaseRational.actual_variance_le_rational N j Q hQ1 ds.prod
  rw [totient_eq_phi hn hp] at h
  have he : variance (qWindow N (sourceIndex i) j Q hQ) ds.prod =
      variance (qWindow N 6 j Q hQ1) ds.prod := by
    simp only [variance, ceiling, qWindow,
      (q_cuts_eq_index6 i j).1,
      (q_cuts_eq_index6 i j).2]
  rw [he]
  simpa only [qVariance, Run67QBaseRational.rationalCeiling,
    density_eq hn hp, correction_eq hn hp, Rat.cast_mul, Rat.cast_min,
    Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h

end
end Section4Integration.Run5NextQMomentRational

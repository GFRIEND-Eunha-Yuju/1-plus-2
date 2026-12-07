import Section4Integration.Run1RMomentRational
import Section4Integration.FirstCellConductorProducts

/-! Exact rational form of the certified original-cell-1 R variance.
Both conductor-dependent minima and the full upper-ramp carrier are retained.
No source-cell or character-budget conclusion is asserted by this module. -/
namespace Section4Integration.Run1RConductorRational
open Section4 Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1CharacterParameters Section4Integration.Run1FiniteMeans
open Section4Integration.Run1RMomentRational
open Section4Integration.FirstCellConductorProducts
open FirstCellCharacterAverage
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def diagonal (j : Fin 5) : ℚ := (rDiagonalNumerator j:ℚ) / 10^12

def rVariance (j : Fin 5) (ds : List ℕ) : ℚ :=
  (phi ds:ℚ) * min (diagonal j + (rCompanionInteger j:ℚ) / (ds.prod:ℚ))
    (diagonal j * ((primitiveCount ds:ℚ) / (phi ds:ℚ)) +
      min (diagonal j * (rSpanInteger j:ℚ) / 2) (rCompanionInteger j:ℚ) *
        ((spacingNumerator ds:ℚ) / ((ds.prod:ℚ)*(phi ds:ℚ))))

theorem actual_variance_le (N : ℕ) (j : Fin 5) (ds : List ℕ)
    (hn : ds.Nodup) (hp : PrimeTable ds) :
    variance (rWindow N 1 j) ds.prod ≤ (rVariance j ds:ℝ) := by
  have h := actual_variance_le_rational N ds.prod j
  rw [totient_eq_phi hn hp] at h
  simpa only [rVariance, diagonal, rationalCeiling, density_eq hn hp, correction_eq hn hp,
    Rat.cast_mul, Rat.cast_min, Rat.cast_add, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using h

end
end Section4Integration.Run1RConductorRational

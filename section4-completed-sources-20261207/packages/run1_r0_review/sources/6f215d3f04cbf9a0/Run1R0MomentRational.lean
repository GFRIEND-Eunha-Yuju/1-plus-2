import Section4Integration.Run1R0ScalarCertificates

/-! Actual original Run1 cell 1, group 0 R moments.  The constants below
are proved outward ceilings for the full upper +4/5 carrier, not narrow
plateau moments.  No numerical or analytic budget is supplied by callers. -/
namespace Section4Integration.Run1R0MomentRational
open Real Section4Integration.Run1R0ScalarCertificates
open Section4Integration.Run1RMomentCertificates Section4Integration.Run1RScalarExpressions
open TripleScalarGrid435 TripleScalarExpr435 Section4Integration.Run1FiniteMeans
open FirstCellQMomentCertificates (density_nonneg correction_nonneg)
open FirstCellPrimitiveMoments FirstCellCharacterAverage FirstCellSharpSpacing
open Section4Integration.Run1GroupedCharacters
open Section4Integration.PrimeWindowRampContract Section4Integration.Run1OwnedGroups
open Section4.WeightedConvertedTriple ChenSections.SharedWindows
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem diagonalCeiling_le_rational :
    rDiagonalCeiling (0:Fin 5) ≤ (rDiagonalNumerator:ℝ)/10^12 := by
  calc
    rDiagonalCeiling (0:Fin 5) ≤ ((rDiagonalNumerator * 10^12:ℤ):ℝ)/(precision:ℝ) :=
      ceiling_le_of_check false (0:Fin 5) _ diagonal_check
    _ = (rDiagonalNumerator:ℝ)/10^12 := by norm_num [precision]; ring

theorem companionCeiling_le_integer :
    rCompanionCeiling (0:Fin 5) ≤ (rCompanionInteger:ℝ) := by
  calc
    rCompanionCeiling (0:Fin 5) ≤ ((rCompanionInteger * 10^24:ℤ):ℝ)/(precision:ℝ) :=
      ceiling_le_of_check true (0:Fin 5) _ companion_check
    _ = (rCompanionInteger:ℝ) := by norm_num [precision]

theorem rSpan_le_integer :
    Run1RMomentCertificates.rSpan (0:Fin 5) ≤ (rSpanInteger:ℝ) := by
  calc
    Run1RMomentCertificates.rSpan (0:Fin 5) = (spanExpr (0:Fin 5)).value := (spanExpr_value _).symm
    _ ≤ ((spanExpr (0:Fin 5)).grid.hi:ℝ)/(precision:ℝ) := (Expr.sound _).2
    _ ≤ ((rSpanInteger * 10^24:ℤ):ℝ)/(precision:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast span_check)
        (by exact_mod_cast precision_pos.le)
    _ = (rSpanInteger:ℝ) := by norm_num [precision]

/-- Fixed rational D,C,S.  Both conductor-dependent minima are retained. -/
def rationalCeiling (f : ℕ) : ℝ :=
  let D := (rDiagonalNumerator:ℝ)/10^12
  let C := (rCompanionInteger:ℝ)
  let S := (rSpanInteger:ℝ)
  min (D+C/f) (D*density f + min (D*S/2) C*correction f)

theorem certificate_le_rational (f : ℕ) :
    rFibreCertificate f (0:Fin 5) ≤ rationalCeiling f := by
  have hD := diagonalCeiling_le_rational
  have hC := companionCeiling_le_integer
  have hS := rSpan_le_integer
  have hD0 := (rDiagonalCeiling_nonneg (0:Fin 5)).trans hD
  apply min_le_min
  · exact add_le_add hD (div_le_div_of_nonneg_right hC (Nat.cast_nonneg f))
  · exact add_le_add (mul_le_mul_of_nonneg_right hD (density_nonneg f))
      (mul_le_mul_of_nonneg_right
        (min_le_min (div_le_div_of_nonneg_right
          (mul_le_mul hD hS (Run1RMomentCertificates.rSpan_nonneg (0:Fin 5)) hD0) (by norm_num)) hC)
        (correction_nonneg f))

theorem rationalCeiling_nonneg (f : ℕ) : 0 ≤ rationalCeiling f := by
  have hD := (rDiagonalCeiling_nonneg (0:Fin 5)).trans diagonalCeiling_le_rational
  have hC := (rCompanionCeiling_nonneg (0:Fin 5)).trans companionCeiling_le_integer
  have hS := (Run1RMomentCertificates.rSpan_nonneg (0:Fin 5)).trans rSpan_le_integer
  have hd := density_nonneg f
  have hc := correction_nonneg f
  unfold rationalCeiling
  dsimp only
  positivity

theorem actual_diagonal_le_rational (N : ℕ) :
    Run1RMomentCertificates.rDiagonal N (0:Fin 5) ≤ (rDiagonalNumerator:ℝ)/10^12 :=
  (actual_rDiagonal_le N (0:Fin 5)).trans diagonalCeiling_le_rational

theorem actual_companion_le_rational (N : ℕ) :
    Run1RMomentCertificates.rCompanion N (0:Fin 5) ≤ (rCompanionInteger:ℝ) :=
  (actual_rCompanion_le N (0:Fin 5)).trans companionCeiling_le_integer

theorem actual_ceiling_le_rational (N f : ℕ) :
    Run1FiniteMeans.ceiling (rWindow N (1:Fin 16) (0:Fin 5)) f ≤ rationalCeiling f :=
  (actual_ceiling_le_certificate N f (0:Fin 5)).trans (certificate_le_rational f)

theorem actual_variance_le_rational (N f : ℕ) :
    Run1FiniteMeans.variance (rWindow N (1:Fin 16) (0:Fin 5)) f ≤
      (f.totient:ℝ) * rationalCeiling f :=
  mul_le_mul_of_nonneg_left (actual_ceiling_le_rational N f) (Nat.cast_nonneg _)

theorem actual_primitive_mean_le_rational (N f : ℕ)
    (hf : 0<f) (hs : Squarefree f) (ho : Odd f) (t : ℝ) :
    (∑ ψ ∈ conductorFibre f,
      ‖weightedThirdColumn (runR N (1:Fin 16) (0:Fin 5))
        (wholeWeight (1:Fin 16) (0:Fin 5)) ψ t‖^2) / f.totient ≤ rationalCeiling f :=
  (actual_primitive_mean_le_certificate N f (0:Fin 5) hf hs ho t).trans
    (certificate_le_rational f)

end
end Section4Integration.Run1R0MomentRational

import Section4Integration.Run2R0ScalarCertificates
import Section4Integration.Run2R1ScalarCertificates
import Section4Integration.Run2R2ScalarCertificates
import Section4Integration.Run2R3ScalarCertificates
import Section4Integration.Run2R4ScalarCertificates

/-! Actual original Run1 source index2, all five groups R moments.  The constants below
are proved outward ceilings for the full upper +4/5 carrier, not narrow
plateau moments.  No numerical or analytic budget is supplied by callers. -/
namespace Section4Integration.Run2RMomentRational
open Real
open Section4Integration.Run2RMomentCertificates Section4Integration.Run2RScalarExpressions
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

def rDiagonalNumerator : Fin 5 → ℤ :=
  ![Run2R0ScalarCertificates.rDiagonalNumerator,
    Run2R1ScalarCertificates.rDiagonalNumerator,
    Run2R2ScalarCertificates.rDiagonalNumerator,
    Run2R3ScalarCertificates.rDiagonalNumerator,
    Run2R4ScalarCertificates.rDiagonalNumerator]

def rCompanionInteger : Fin 5 → ℤ :=
  ![Run2R0ScalarCertificates.rCompanionInteger,
    Run2R1ScalarCertificates.rCompanionInteger,
    Run2R2ScalarCertificates.rCompanionInteger,
    Run2R3ScalarCertificates.rCompanionInteger,
    Run2R4ScalarCertificates.rCompanionInteger]

def rSpanInteger : Fin 5 → ℤ :=
  ![Run2R0ScalarCertificates.rSpanInteger,
    Run2R1ScalarCertificates.rSpanInteger,
    Run2R2ScalarCertificates.rSpanInteger,
    Run2R3ScalarCertificates.rSpanInteger,
    Run2R4ScalarCertificates.rSpanInteger]

theorem diagonal_check (i : Fin 5) :
    (totalGrid false i).hi ≤ rDiagonalNumerator i * 10^12 := by
  fin_cases i
  · exact Run2R0ScalarCertificates.diagonal_check
  · exact Run2R1ScalarCertificates.diagonal_check
  · exact Run2R2ScalarCertificates.diagonal_check
  · exact Run2R3ScalarCertificates.diagonal_check
  · exact Run2R4ScalarCertificates.diagonal_check

theorem companion_check (i : Fin 5) :
    (totalGrid true i).hi ≤ rCompanionInteger i * 10^24 := by
  fin_cases i
  · exact Run2R0ScalarCertificates.companion_check
  · exact Run2R1ScalarCertificates.companion_check
  · exact Run2R2ScalarCertificates.companion_check
  · exact Run2R3ScalarCertificates.companion_check
  · exact Run2R4ScalarCertificates.companion_check

theorem span_check (i : Fin 5) :
    (spanExpr i).grid.hi ≤ rSpanInteger i * 10^24 := by
  fin_cases i
  · exact Run2R0ScalarCertificates.span_check
  · exact Run2R1ScalarCertificates.span_check
  · exact Run2R2ScalarCertificates.span_check
  · exact Run2R3ScalarCertificates.span_check
  · exact Run2R4ScalarCertificates.span_check

theorem diagonalCeiling_le_rational (i : Fin 5) :
    rDiagonalCeiling i ≤ (rDiagonalNumerator i:ℝ)/10^12 := by
  calc
    rDiagonalCeiling i ≤ ((rDiagonalNumerator i * 10^12:ℤ):ℝ)/(precision:ℝ) :=
      ceiling_le_of_check false i _ (diagonal_check i)
    _ = (rDiagonalNumerator i:ℝ)/10^12 := by norm_num [precision]; ring

theorem companionCeiling_le_integer (i : Fin 5) :
    rCompanionCeiling i ≤ (rCompanionInteger i:ℝ) := by
  calc
    rCompanionCeiling i ≤ ((rCompanionInteger i * 10^24:ℤ):ℝ)/(precision:ℝ) :=
      ceiling_le_of_check true i _ (companion_check i)
    _ = (rCompanionInteger i:ℝ) := by norm_num [precision]

theorem rSpan_le_integer (i : Fin 5) :
    Run2RMomentCertificates.rSpan i ≤ (rSpanInteger i:ℝ) := by
  calc
    Run2RMomentCertificates.rSpan i = (spanExpr i).value := (spanExpr_value _).symm
    _ ≤ ((spanExpr i).grid.hi:ℝ)/(precision:ℝ) := (Expr.sound _).2
    _ ≤ ((rSpanInteger i * 10^24:ℤ):ℝ)/(precision:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast span_check i)
        (by exact_mod_cast precision_pos.le)
    _ = (rSpanInteger i:ℝ) := by norm_num [precision]

/-- Fixed rational D,C,S.  Both conductor-dependent minima are retained. -/
def rationalCeiling (i : Fin 5) (f : ℕ) : ℝ :=
  let D := (rDiagonalNumerator i:ℝ)/10^12
  let C := (rCompanionInteger i:ℝ)
  let S := (rSpanInteger i:ℝ)
  min (D+C/f) (D*density f + min (D*S/2) C*correction f)

theorem certificate_le_rational (f : ℕ) (i : Fin 5) :
    rFibreCertificate f i ≤ rationalCeiling i f := by
  have hD := diagonalCeiling_le_rational i
  have hC := companionCeiling_le_integer i
  have hS := rSpan_le_integer i
  have hD0 := (rDiagonalCeiling_nonneg i).trans hD
  apply min_le_min
  · exact add_le_add hD (div_le_div_of_nonneg_right hC (Nat.cast_nonneg f))
  · exact add_le_add (mul_le_mul_of_nonneg_right hD (density_nonneg f))
      (mul_le_mul_of_nonneg_right
        (min_le_min (div_le_div_of_nonneg_right
          (mul_le_mul hD hS (Run2RMomentCertificates.rSpan_nonneg i) hD0) (by norm_num)) hC)
        (correction_nonneg f))

theorem rationalCeiling_nonneg (f : ℕ) (i : Fin 5) : 0 ≤ rationalCeiling i f := by
  have hD := (rDiagonalCeiling_nonneg i).trans (diagonalCeiling_le_rational i)
  have hC := (rCompanionCeiling_nonneg i).trans (companionCeiling_le_integer i)
  have hS := (Run2RMomentCertificates.rSpan_nonneg i).trans (rSpan_le_integer i)
  have hd := density_nonneg f
  have hc := correction_nonneg f
  unfold rationalCeiling
  dsimp only
  positivity

theorem actual_diagonal_le_rational (N : ℕ) (i : Fin 5) :
    Run2RMomentCertificates.rDiagonal N i ≤ (rDiagonalNumerator i:ℝ)/10^12 :=
  (actual_rDiagonal_le N i).trans (diagonalCeiling_le_rational i)

theorem actual_companion_le_rational (N : ℕ) (i : Fin 5) :
    Run2RMomentCertificates.rCompanion N i ≤ (rCompanionInteger i:ℝ) :=
  (actual_rCompanion_le N i).trans (companionCeiling_le_integer i)

theorem actual_ceiling_le_rational (N f : ℕ) (i : Fin 5) :
    Run1FiniteMeans.ceiling (rWindow N (2:Fin 16) i) f ≤ rationalCeiling i f :=
  (actual_ceiling_le_certificate N f i).trans (certificate_le_rational f i)

theorem actual_variance_le_rational (N f : ℕ) (i : Fin 5) :
    Run1FiniteMeans.variance (rWindow N (2:Fin 16) i) f ≤
      (f.totient:ℝ) * rationalCeiling i f :=
  mul_le_mul_of_nonneg_left (actual_ceiling_le_rational N f i) (Nat.cast_nonneg _)

theorem actual_primitive_mean_le_rational (N f : ℕ) (i : Fin 5)
    (hf : 0<f) (hs : Squarefree f) (ho : Odd f) (t : ℝ) :
    (∑ ψ ∈ conductorFibre f,
      ‖weightedThirdColumn (runR N (2:Fin 16) i)
        (wholeWeight (2:Fin 16) i) ψ t‖^2) / f.totient ≤ rationalCeiling i f :=
  (actual_primitive_mean_le_certificate N f i hf hs ho t).trans
    (certificate_le_rational f i)

end
end Section4Integration.Run2RMomentRational

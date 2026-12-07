import Section4Integration.Run1Q0MomentRational
import Section4Integration.Run1Q1MomentRational
import Section4Integration.Run1Q2MomentRational
import Section4Integration.Run1Q3MomentRational
import Section4Integration.Run1Q4MomentRational

namespace Section4Integration.Run1QMomentRational
open Section4Integration.Run1OwnedGroups Section4Integration.Run1FiniteMeans
open FirstCellPrimitiveMoments FirstCellCharacterAverage FirstCellSharpSpacing
open Section4.WeightedConvertedTriple ChenSections.SharedWindows
open scoped BigOperators Classical
set_option autoImplicit false
set_option Elab.async false

def diagonalUpper (i : Fin 5) : ℚ :=
  ![Run1Q0MomentRational.diagonalUpper, Run1Q1MomentRational.diagonalUpper, Run1Q2MomentRational.diagonalUpper, Run1Q3MomentRational.diagonalUpper, Run1Q4MomentRational.diagonalUpper] i

def companionUpper (i : Fin 5) : ℚ :=
  ![Run1Q0MomentRational.companionUpper, Run1Q1MomentRational.companionUpper, Run1Q2MomentRational.companionUpper, Run1Q3MomentRational.companionUpper, Run1Q4MomentRational.companionUpper] i

def spanUpper (i : Fin 5) : ℚ :=
  ![Run1Q0MomentRational.spanUpper, Run1Q1MomentRational.spanUpper, Run1Q2MomentRational.spanUpper, Run1Q3MomentRational.spanUpper, Run1Q4MomentRational.spanUpper] i

noncomputable def rationalCeiling (i : Fin 5) (f : ℕ) : ℝ :=
  min ((diagonalUpper i:ℝ)+(companionUpper i:ℝ)/f)
    ((diagonalUpper i:ℝ)*density f +
      min ((diagonalUpper i:ℝ)*(spanUpper i:ℝ)/2) (companionUpper i:ℝ)*correction f)

theorem actual_diagonal_le_rational (N : ℕ) (i : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) i) :
    diagonalMoment Q (fun _ => (1:ℂ)) ≤ (diagonalUpper i:ℝ) := by
  fin_cases i
  · exact Run1Q0MomentRational.actual_diagonal_le_rational N Q hQ
  · exact Run1Q1MomentRational.actual_diagonal_le_rational N Q hQ
  · exact Run1Q2MomentRational.actual_diagonal_le_rational N Q hQ
  · exact Run1Q3MomentRational.actual_diagonal_le_rational N Q hQ
  · exact Run1Q4MomentRational.actual_diagonal_le_rational N Q hQ

theorem actual_companion_le_rational (N : ℕ) (i : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) i) :
    companionSpacing Q (Real.exp ((Run1OwnedGroups.qRight (1:Fin 16) i:ℚ):ℝ)) ≤
      (companionUpper i:ℝ) := by
  fin_cases i
  · exact Run1Q0MomentRational.actual_companion_le_rational N Q hQ
  · exact Run1Q1MomentRational.actual_companion_le_rational N Q hQ
  · exact Run1Q2MomentRational.actual_companion_le_rational N Q hQ
  · exact Run1Q3MomentRational.actual_companion_le_rational N Q hQ
  · exact Run1Q4MomentRational.actual_companion_le_rational N Q hQ

theorem actual_ceiling_le_rational (N : ℕ) (i : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) i) (f : ℕ) :
    ceiling (qWindow N 1 i Q hQ) f ≤ rationalCeiling i f := by
  fin_cases i
  · exact Run1Q0MomentRational.actual_ceiling_le_rational N Q hQ f
  · exact Run1Q1MomentRational.actual_ceiling_le_rational N Q hQ f
  · exact Run1Q2MomentRational.actual_ceiling_le_rational N Q hQ f
  · exact Run1Q3MomentRational.actual_ceiling_le_rational N Q hQ f
  · exact Run1Q4MomentRational.actual_ceiling_le_rational N Q hQ f

theorem actual_variance_le_rational (N : ℕ) (i : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) i) (f : ℕ) :
    variance (qWindow N 1 i Q hQ) f ≤ (f.totient:ℝ)*rationalCeiling i f :=
  mul_le_mul_of_nonneg_left (actual_ceiling_le_rational N i Q hQ f) (Nat.cast_nonneg _)

theorem actual_primitive_mean_le_rational (N : ℕ) (i : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) i)
    {f : ℕ} (hf : 0<f) (hs : Squarefree f) (ho : Odd f) (t : ℝ) :
    (∑ ψ ∈ conductorFibre f,
      ‖weightedThirdColumn Q (fun _ => (1:ℂ)) ψ t‖^2) / f.totient ≤
        rationalCeiling i f :=
  (primitive_mean_le (qWindow N 1 i Q hQ) hf hs ho t).trans
    (actual_ceiling_le_rational N i Q hQ f)

end Section4Integration.Run1QMomentRational

import Section4Integration.ParametricDoubleRamp
import Section4Integration.PaperNormalizedAssembly
import Section4Integration.ClassifiedSourceTriples
import Section4Integration.PaperSignedSmoothing

/-! Source bridges rebuilt against the exact numerical parent.  These lemmas
transport the genuine double-ramp identity through the source normalization;
they neither remove the long-long remainder nor assume a numerical budget. -/
namespace Section4Integration.NumericSourceBridge
noncomputable section
open Real Finset
open Section4Integration.ParametricDoubleRamp
open Section4Integration.PaperNormalizedAssembly
set_option autoImplicit false
set_option Elab.async false

theorem normalizedGroup_sub (quadratic : Bool) (N : ℕ) (a b : ℝ) :
    normalizedGroup quadratic N (a-b) =
      normalizedGroup quadratic N a - normalizedGroup quadratic N b := by
  unfold normalizedGroup
  ring

theorem normalized_pairMass_eq_effective_sub_longLong
    (quadratic : Bool) (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β : ℝ) :
    normalizedGroup quadratic N (pairMass w C Q V J N β) =
      normalizedGroup quadratic N (broadMass w C Q (w.effectiveCarrier V) J N β) -
      normalizedGroup quadratic N (longLongMass w C Q V J N β) := by
  rw [pairMass_eq_effective_sub_longLong w hw, normalizedGroup_sub]

theorem normalized_pairMass_le_effective
    (quadratic : Bool) (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β : ℝ)
    (hβ : 0 < β) (hH : Section4.ConvertedMajorant.harmonic J ≤ β)
    (hC : ∀ q ∈ Q, 0 ≤ C q) :
    normalizedGroup quadratic N (pairMass w C Q V J N β) ≤
      normalizedGroup quadratic N (broadMass w C Q (w.effectiveCarrier V) J N β) := by
  rw [normalized_pairMass_eq_effective_sub_longLong quadratic w hw]
  exact sub_le_self _ (normalizedGroup_nonneg quadratic N
    (longLongMass_nonneg w C Q V J N β hβ hH hC))

theorem normalized_pairMass_eq_effective_of_product_support
    (quadratic : Bool) (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β u : ℝ)
    (hN : 0 < N) (hβ : log (N:ℝ) ≤ β) (hcut : β ≤ u + 2*w.middle)
    (hQ : ∀ q ∈ Q, q.Prime ∧ u ≤ log (q:ℝ)) (hV : ∀ p ∈ V, p.Prime) :
    normalizedGroup quadratic N (pairMass w C Q V J N β) =
      normalizedGroup quadratic N (broadMass w C Q (w.effectiveCarrier V) J N β) := by
  rw [pairMass_eq_effective_of_product_support w hw C Q V J N β u hN hβ hcut hQ hV]

end
end Section4Integration.NumericSourceBridge

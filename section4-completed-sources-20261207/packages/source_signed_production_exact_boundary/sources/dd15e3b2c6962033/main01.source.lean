import SignedProductionRegrouping

/-!
The literal/shifted long-ramp boundary is exactly a compact triangular ramp.
It is retained in the same signed-divisor production sum, never dropped or
replaced by absolute sieve coefficients. No numerical budget is assumed here.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Section4Integration.SignedProductionBoundary
open scoped BigOperators Classical
open Section4 Section4.Strategy Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration.PrimeWindowPlateau Section4Integration.PrimeWindowRampContract
open Section4Integration.RosserProductionUpperSmoothing
open Section4Integration.ParametricDoubleRamp
open Section4Integration.SignedProductionRegrouping
noncomputable section

/-- A unit-height tent; its plateau consists only of the source breakpoint. -/
def tent (w : Window) (p : ℕ) : ℝ :=
  asymmetricG w.transition w.transition w.middle w.middle (Real.log (p:ℝ))

theorem clamped_difference (x : ℝ) :
    max 0 (min 1 (x+1)) - max 0 (min 1 x) =
      max 0 (min 1 (min (x+1) (1-x))) := by
  by_cases h0 : x ≤ 0
  · by_cases hm : x+1 ≤ 0
    · rw [min_eq_right (by linarith : x+1 ≤ 1), max_eq_left hm,
        min_eq_right (by linarith : x ≤ 1), max_eq_left h0,
        min_eq_left (by linarith : x+1 ≤ 1-x),
        min_eq_right (by linarith : x+1 ≤ 1), max_eq_left hm]
      ring
    · rw [min_eq_right (by linarith : x+1 ≤ 1), max_eq_right (le_of_not_ge hm),
        min_eq_right (by linarith : x ≤ 1), max_eq_left h0,
        min_eq_left (by linarith : x+1 ≤ 1-x),
        min_eq_right (by linarith : x+1 ≤ 1), max_eq_right (le_of_not_ge hm)]
      ring
  · have hx : 0 ≤ x := le_of_not_ge h0
    by_cases h1 : x ≤ 1
    · rw [min_eq_left (by linarith : 1 ≤ x+1), max_eq_right (by norm_num : (0:ℝ) ≤ 1),
        min_eq_right h1, max_eq_right hx,
        min_eq_right (by linarith : 1-x ≤ x+1),
        min_eq_right (by linarith : 1-x ≤ 1), max_eq_right (by linarith : 0 ≤ 1-x)]
    · rw [min_eq_left (by linarith : 1 ≤ x+1), max_eq_right (by norm_num : (0:ℝ) ≤ 1),
        min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num : (0:ℝ) ≤ 1),
        min_eq_right (by linarith : 1-x ≤ x+1),
        min_eq_right (by linarith : 1-x ≤ 1), max_eq_left (by linarith : 1-x ≤ 0)]
      ring

theorem asymmetricG_left_of_le_upper {a b A U x : ℝ} (hb : 0 < b) (hx : x ≤ U) :
    asymmetricG a b A U x = max 0 (min 1 ((x-(A-a))/a)) := by
  have hr : 1 ≤ (U+b-x)/b := (le_div_iff₀ hb).2 (by linarith)
  unfold asymmetricG
  rw [← min_assoc, min_eq_left ((min_le_left _ _).trans hr)]

theorem asymmetricG_right_of_ge_lower {a b A U x : ℝ} (ha : 0 < a) (hx : A ≤ x) :
    asymmetricG a b A U x = max 0 (min 1 ((U+b-x)/b)) := by
  have hl : 1 ≤ (x-(A-a))/a := (le_div_iff₀ ha).2 (by linarith)
  unfold asymmetricG
  rw [← min_assoc, min_eq_left hl]

/-- Exact pointwise identity, including the two wings and both endpoints. -/
theorem shifted_plateau_difference {a b M U : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hMU : M+a ≤ U) (x : ℝ) :
    asymmetricG a b M U x - asymmetricG a b (M+a) U x =
      asymmetricG a a M M x := by
  by_cases hx : x ≤ U
  · rw [asymmetricG_left_of_le_upper hb hx, asymmetricG_left_of_le_upper hb hx]
    have hleft : (x-(M-a))/a = (x-M)/a+1 := by field_simp; ring
    have hshift : (x-(M+a-a))/a = (x-M)/a := by congr 1; ring
    have hright : (M+a-x)/a = 1-(x-M)/a := by field_simp; ring
    simp only [asymmetricG, hleft, hshift, hright]
    exact clamped_difference _
  · have h1 := asymmetricG_right_of_ge_lower ha (show M ≤ x by linarith)
    have h2 := asymmetricG_right_of_ge_lower ha (show M+a ≤ x by linarith)
    rw [h1, h2, sub_self, asymmetricG_zero_right ha (show M+a ≤ x by linarith)]

theorem boundary_eq_tent (w : Window) (hw : w.Valid) (p : ℕ) :
    boundary w p = tent w p := by
  change asymmetricG w.transition w.rightWidth w.middle w.upper (Real.log (p:ℝ)) -
    asymmetricG w.transition w.rightWidth (w.middle+w.transition) w.upper
      (Real.log (p:ℝ)) = _
  exact shifted_plateau_difference hw.2.2.1 hw.2.1 hw.2.2.2.2 _

theorem boundary_nonneg (w : Window) (hw : w.Valid) (p : ℕ) : 0 ≤ boundary w p := by
  rw [boundary_eq_tent w hw]
  exact asymmetricG_nonneg _ _ _ _ _

theorem boundary_le_one (w : Window) (hw : w.Valid) (p : ℕ) : boundary w p ≤ 1 := by
  rw [boundary_eq_tent w hw]
  exact asymmetricG_le_one _ _ _ _ _

theorem tent_zero_left (w : Window) (ht : 0 < w.transition) (p : ℕ)
    (hp : Real.log (p:ℝ) ≤ w.middle-w.transition) : tent w p = 0 :=
  asymmetricG_zero_left ht hp

theorem tent_zero_right (w : Window) (ht : 0 < w.transition) (p : ℕ)
    (hp : w.middle+w.transition ≤ Real.log (p:ℝ)) : tent w p = 0 :=
  asymmetricG_zero_right ht hp

/-- Only primes strictly inside the transition window can contribute. -/
def activeBoundary (w : Window) (V : Finset ℕ) : Finset ℕ :=
  V.filter (fun p => w.middle-w.transition < Real.log (p:ℝ) ∧
    Real.log (p:ℝ) < w.middle+w.transition)

theorem boundaryMass_eq_tent (w : Window) (hw : w.Valid)
    (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) :
    boundaryMass w K Q V = mass K Q V w.short (tent w) / 2 := by
  unfold boundaryMass
  rw [show boundary w = tent w from funext (boundary_eq_tent w hw)]

theorem boundaryMass_eq_active (w : Window) (hw : w.Valid)
    (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) :
    boundaryMass w K Q V =
      (∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ activeBoundary w V,
        K q r s * w.short r * tent w s) / 2 := by
  rw [boundaryMass_eq_tent w hw]
  unfold mass
  congr 1
  apply Finset.sum_congr rfl; intro q _
  apply Finset.sum_congr rfl; intro r _
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro s hs hso
  have hnot : ¬(w.middle-w.transition < Real.log (s:ℝ) ∧
      Real.log (s:ℝ) < w.middle+w.transition) := by
    intro h; exact hso (Finset.mem_filter.mpr ⟨hs,h⟩)
  by_cases hl : Real.log (s:ℝ) ≤ w.middle-w.transition
  · rw [tent_zero_left w hw.2.2.1 s hl, mul_zero]
  · have hh : w.middle+w.transition ≤ Real.log (s:ℝ) := by
      by_contra hn; exact hnot ⟨lt_of_not_ge hl, lt_of_not_ge hn⟩
    rw [tent_zero_right w hw.2.2.1 s hh, mul_zero]

/-- Positivity is used only for the whole kernel, not individual signed terms. -/
theorem boundaryMass_nonneg (w : Window) (hw : w.Valid)
    (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) (hK : ∀ q r s, 0 ≤ K q r s) :
    0 ≤ boundaryMass w K Q V := by
  rw [boundaryMass_eq_tent w hw]
  exact div_nonneg (mass_nonneg K Q V w.short (tent w) hK
    (fun p => asymmetricG_nonneg _ _ _ _ _) (fun p => asymmetricG_nonneg _ _ _ _ _))
    (by norm_num)

end
end Section4Integration.SignedProductionBoundary

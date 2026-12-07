import Section4Integration.SourceWeightDoubleRamp
import Section4Integration.LinearWstarIntegralBounds

/-!
The actual asymmetric effective carrier is compared with the actual linear
primeWeight column. Only the unused right endpoint is enlarged; the left
endpoint, Wstar scales, and removed prime prefix remain unchanged. This
eliminates an analytic column premise, not a numerical budget.
-/
namespace TripleLinearEffectiveColumn435
noncomputable section
open scoped BigOperators Classical
open Real Section4.TriangularMajorant
open Section4Integration.PrimeWindowPlateau
open Section4Integration.PrimeWindowRampContract
open Section4Integration.ParametricDoubleRamp
open Section4Integration.LinearWstarIntegralBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The enlarged right plateau preserves exactly the original left ramp. -/
theorem asymmetricG_le_right_enlarged {a b A U x : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    asymmetricG a b A U x ≤ G a A (U+b) x := by
  by_cases hx : x ≤ U+b
  · have hR : 1 ≤ (U+b+a-x)/a := (le_div_iff₀ ha).mpr (by linarith)
    unfold asymmetricG G
    apply max_le_max le_rfl
    apply le_min (min_le_left _ _)
    exact le_min ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans hR)
  · rw [asymmetricG_zero_right hb (le_of_not_ge hx)]
    change 0 ≤ max 0 _
    exact le_max_left _ _

/-- Original prime and coprimality conditions are retained on the effective
carrier. The larger prime window is an actual finite set, not a proxy mass. -/
theorem effectiveCarrier_subset_primeWindow (w : Window) (V : Finset ℕ)
    (N : ℕ) (hl : 0 < w.leftWidth)
    (hV : ∀ s ∈ V, s.Prime ∧ s.Coprime N) :
    w.effectiveCarrier V ⊆
      primeWindow N w.leftWidth w.lower (w.upper+w.rightWidth) := by
  intro s hs
  obtain ⟨hsV, hslo, hshi⟩ := Finset.mem_filter.mp hs
  obtain ⟨hp, hc⟩ := hV s hsV
  exact mem_primeWindow.mpr ⟨hp, hc, hslo, by linarith⟩

/-- Nonnegativity is required of the full Wstar kernel, never of a signed
Rosser coefficient or an individual character. -/
theorem primeWeight_nonneg (J N q r s : ℕ) {δ c η A U : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c) (hJc : (J:ℝ)*c ≤ 1) :
    0 ≤ Section4Integration.LinearPrimeRosser.primeWeight J N δ c η A U q r s := by
  apply mul_nonneg (le_max_left _ _)
  exact Wstar_nonneg hδ hc hJc
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The actual fixed-q,r third-prime sum embeds monotonically into the
accepted primeWeight column, with all Wstar scales unchanged. -/
theorem effective_column_le_primeWeight (w : Window) (V : Finset ℕ)
    (J N q r : ℕ) {δ c : ℝ}
    (hl : 0 < w.leftWidth) (hr : 0 < w.rightWidth)
    (hV : ∀ s ∈ V, s.Prime ∧ s.Coprime N)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hJc : (J:ℝ)*c ≤ 1) :
    (∑ s ∈ w.effectiveCarrier V,
      Wstar δ c J (((q*r*s:ℕ):ℝ)/(N:ℝ)) * w.whole s) ≤
    ∑ s ∈ primeWindow N w.leftWidth w.lower (w.upper+w.rightWidth),
      Section4Integration.LinearPrimeRosser.primeWeight J N δ c
        w.leftWidth w.lower (w.upper+w.rightWidth) q r s := by
  calc
    _ ≤ ∑ s ∈ w.effectiveCarrier V,
        Section4Integration.LinearPrimeRosser.primeWeight J N δ c
          w.leftWidth w.lower (w.upper+w.rightWidth) q r s := by
      apply Finset.sum_le_sum
      intro s _
      have hW := Wstar_nonneg hδ hc hJc
        (div_nonneg (Nat.cast_nonneg (q*r*s)) (Nat.cast_nonneg N))
      simpa only [Section4Integration.LinearPrimeRosser.primeWeight,
        Window.whole, mul_comm] using
        mul_le_mul_of_nonneg_right (asymmetricG_le_right_enlarged hl hr
          (A := w.lower) (U := w.upper) (x := log (s:ℝ))) hW
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (effectiveCarrier_subset_primeWindow w V N hl hV)
      (fun s _ _ => primeWeight_nonneg J N q r s hδ hc hJc)

/-- Genuine analytic closure of the asymmetric third-prime column. There is
no upper cap on the logarithmic domain and no moment/integral/budget premise.
The directed integral keeps the removed prefix with its negative sign. -/
theorem effective_column_le_directed (w : Window) (V : Finset ℕ)
    (J N q r : ℕ) {δ c : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hrp : 0 < r)
    (hl : 0 < w.leftWidth) (hr : 0 < w.rightWidth)
    (hL : 381/25 ≤ w.lower-w.leftWidth)
    (hV : ∀ s ∈ V, s.Prime ∧ s.Coprime N)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hJc : (J:ℝ)*c ≤ 1) :
    (∑ s ∈ w.effectiveCarrier V,
      Wstar δ c J (((q*r*s:ℕ):ℝ)/(N:ℝ)) * w.whole s) ≤
    columnUpper (w.lower-w.leftWidth) ((N:ℝ)/((q:ℝ)*(r:ℝ))) δ c J := by
  exact (effective_column_le_primeWeight w V J N q r hl hr hV hδ hc hJc).trans
    (actual_linear_column_bounds J N q r hN hq hrp
      (U := w.upper+w.rightWidth) hl hL hδ c).2

/-- The preceding bound applies definitionally to the false branch of the
actual source productWeight, not to the quadratic clippedWeight. -/
theorem source_false_column_le_directed (w : Window) (V : Finset ℕ)
    (J N q r : ℕ) (β : ℝ) {δ c : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hrp : 0 < r)
    (hl : 0 < w.leftWidth) (hr : 0 < w.rightWidth)
    (hL : 381/25 ≤ w.lower-w.leftWidth)
    (hV : ∀ s ∈ V, s.Prime ∧ s.Coprime N)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hJc : (J:ℝ)*c ≤ 1) :
    (∑ s ∈ w.effectiveCarrier V,
      Section4Integration.SourceWeightDoubleRamp.productWeight false J N β δ c
        q r s * w.whole s) ≤
    columnUpper (w.lower-w.leftWidth) ((N:ℝ)/((q:ℝ)*(r:ℝ))) δ c J := by
  exact effective_column_le_directed w V J N q r hN hq hrp hl hr hL hV hδ hc hJc

/-- Iterate the actual column over q and r while retaining their carriers,
ramps and q-dependent correction. No scalar bound is an input. -/
theorem false_effective_broad_le (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ)
    (J N : ℕ) (β : ℝ) {δ c : ℝ}
    (hN : 0 < N) (hQ : ∀ q ∈ Q, 0 < q)
    (hl : 0 < w.leftWidth) (hr : 0 < w.rightWidth)
    (hL : 381/25 ≤ w.lower-w.leftWidth)
    (hV : ∀ s ∈ V, s.Prime ∧ s.Coprime N)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hJc : (J:ℝ)*c ≤ 1)
    (hC : ∀ q ∈ Q, 0 ≤ C q) :
    Section4Integration.SourceWeightDoubleRamp.broadMass w C Q
        (w.effectiveCarrier V) false J N β δ c ≤
    (∑ q ∈ Q, ∑ r ∈ w.effectiveCarrier V,
      (w.whole r * C q) *
        columnUpper (w.lower-w.leftWidth) ((N:ℝ)/((q:ℝ)*(r:ℝ))) δ c J) / 4 := by
  unfold Section4Integration.SourceWeightDoubleRamp.broadMass
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro q hq
  apply Finset.sum_le_sum
  intro r hrV
  have hrp : 0 < r := (hV r (effectiveCarrier_subset w V hrV)).1.pos
  calc
    _ = (w.whole r * C q) *
        (∑ s ∈ w.effectiveCarrier V,
          Section4Integration.SourceWeightDoubleRamp.productWeight false J N β δ c
            q r s * w.whole s) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (source_false_column_le_directed w V J N q r β hN (hQ q hq) hrp
        hl hr hL hV hδ hc hJc)
      (mul_nonneg (asymmetricG_nonneg _ _ _ _ _) (hC q hq))

/-- The real complementary pair is bounded with its entire negative
long-long contribution retained. No cutoff making that remainder vanish
is assumed; in particular this applies to linear recipes beyond the first
paper cell. -/
theorem source_false_pair_le_directed_sub_longLong (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β : ℝ) {δ c : ℝ}
    (hN : 0 < N) (hQ : ∀ q ∈ Q, 0 < q)
    (hL : 381/25 ≤ w.lower-w.leftWidth)
    (hV : ∀ s ∈ V, s.Prime ∧ s.Coprime N)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hJc : (J:ℝ)*c ≤ 1)
    (hC : ∀ q ∈ Q, 0 ≤ C q) :
    Section4Integration.SourceWeightDoubleRamp.pairMass w C Q V false J N β δ c ≤
    (∑ q ∈ Q, ∑ r ∈ w.effectiveCarrier V,
      (w.whole r * C q) *
        columnUpper (w.lower-w.leftWidth) ((N:ℝ)/((q:ℝ)*(r:ℝ))) δ c J) / 4 -
      Section4Integration.SourceWeightDoubleRamp.longLongMass w C Q V false J N β δ c := by
  rw [Section4Integration.SourceWeightDoubleRamp.pairMass_eq_effective_sub_longLong w hw]
  exact sub_le_sub_right
    (false_effective_broad_le w C Q V J N β hN hQ hw.1 hw.2.1 hL hV hδ hc hJc hC) _

end
end TripleLinearEffectiveColumn435

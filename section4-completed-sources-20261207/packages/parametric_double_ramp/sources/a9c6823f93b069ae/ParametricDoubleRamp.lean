import TripleDoubleRamp435

/-!
The parameterized *actual* complementary-ramp finite sum.  This is not a
budget interface: both sides use the original clippedWeight and asymmetricG.
The long-long remainder is retained until a product-support proof removes it.
The first-cell theorem below identifies the existing production groupMass.
This module alone neither identifies other paperCells nor certifies a scalar.
-/
namespace Section4Integration.ParametricDoubleRamp
open scoped BigOperators Classical
open Real Section4.ConvertedMajorant
open Section4Integration.PrimeWindowPlateau
open Section4Integration.PrimeWindowRampContract
open Section4Integration.RosserRetainedProduction
open Section4Integration.RosserProductionWeights
open Section4Integration.RosserProductionFiveGroups
open Section4Integration.RosserProductionLowerCorner
open UpperSmoothingCharacterBridge FirstCellPrincipalComparison
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Geometric data only; no analytic or numerical proof is stored here. -/
structure Window where
  leftWidth : ℝ
  rightWidth : ℝ
  transition : ℝ
  lower : ℝ
  middle : ℝ
  upper : ℝ

def Window.Valid (w : Window) : Prop :=
  0 < w.leftWidth ∧ 0 < w.rightWidth ∧ 0 < w.transition ∧
  w.lower ≤ w.middle ∧ w.middle + w.transition ≤ w.upper

def Window.short (w : Window) (p : ℕ) : ℝ :=
  shortRamp w.leftWidth w.transition w.lower w.middle p

def Window.long (w : Window) (p : ℕ) : ℝ :=
  longRamp w.transition w.rightWidth w.middle w.upper p

def Window.whole (w : Window) (p : ℕ) : ℝ :=
  asymmetricG w.leftWidth w.rightWidth w.lower w.upper (log (p:ℝ))

def productWeight (J N : ℕ) (β : ℝ) (q r s : ℕ) : ℝ :=
  clippedWeight J β (((q*r*s:ℕ):ℝ)/(N:ℝ))

def pairWeight (w : Window) (J N : ℕ) (β : ℝ) (q r s : ℕ) : ℝ :=
  productWeight J N β q r s * w.short r * w.short s / 4 +
  productWeight J N β q r s * w.short r * w.long s / 2

def pairMass (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β : ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V, pairWeight w J N β q r s * C q

def broadMass (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β : ℝ) : ℝ :=
  (∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V,
    productWeight J N β q r s * w.whole r * w.whole s * C q) / 4

def longLongMass (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β : ℝ) : ℝ :=
  (∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V,
    productWeight J N β q r s * w.long r * w.long s * C q) / 4

theorem short_add_long (w : Window) (hw : w.Valid) (p : ℕ) :
    w.short p + w.long p = w.whole p :=
  complementary_decomposition hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 _

theorem productWeight_swap (J N : ℕ) (β : ℝ) (q r s : ℕ) :
    productWeight J N β q r s = productWeight J N β q s r := by
  unfold productWeight
  congr 2
  ring

/-- The long-long term is explicit; it is not silently dropped. -/
theorem symmetrized_pair_with_remainder (w : Window) (hw : w.Valid)
    (J N : ℕ) (β : ℝ) (q r s : ℕ) :
    pairWeight w J N β q r s + pairWeight w J N β q s r =
      (productWeight J N β q r s * w.whole r * w.whole s -
       productWeight J N β q r s * w.long r * w.long s) / 2 := by
  rw [← short_add_long w hw r, ← short_add_long w hw s]
  unfold pairWeight
  rw [← productWeight_swap J N β q r s]
  ring

/-- Exact finite identity for any symmetric r,s carrier and q-only correction. -/
theorem pairMass_eq_broad_sub_longLong (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β : ℝ) :
    pairMass w C Q V J N β = broadMass w C Q V J N β - longLongMass w C Q V J N β := by
  have hp :
      (∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V,
        (pairWeight w J N β q r s * C q + pairWeight w J N β q s r * C q)) =
      ∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V,
        (productWeight J N β q r s * w.whole r * w.whole s -
         productWeight J N β q r s * w.long r * w.long s) * C q / 2 := by
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    rw [← add_mul, symmetrized_pair_with_remainder w hw]
    ring
  have hswap :
      (∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V, pairWeight w J N β q s r * C q) =
        pairMass w C Q V J N β := by
    unfold pairMass
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_comm]
  simp only [sub_mul, sub_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div] at hp
  rw [hswap] at hp
  change pairMass w C Q V J N β + pairMass w C Q V J N β = _ at hp
  unfold broadMass longLongMass
  linarith

/-- The usual geometric cutoff condition, derived from actual product support. -/
theorem long_long_zero (w : Window) (hw : 0 < w.transition)
    (J N q r s : ℕ) (β u : ℝ) (hN : 0 < N)
    (hβ : log (N:ℝ) ≤ β) (hcut : β ≤ u + 2*w.middle)
    (hq : q.Prime) (hqu : u ≤ log (q:ℝ)) (hr : r.Prime) (hs : s.Prime) :
    productWeight J N β q r s * w.long r * w.long s = 0 := by
  by_cases hz : productWeight J N β q r s = 0
  · simp only [hz, zero_mul]
  have hcap := log_product_le_of_weight_ne_zero J N q r s β hN hq hr hs hβ hz
  have hz' (p : ℕ) (hp : log (p:ℝ) ≤ w.middle) : w.long p = 0 := by
    apply asymmetricG_zero_left hw
    linarith
  by_cases hrt : log (r:ℝ) ≤ w.middle
  · rw [hz' r hrt, mul_zero, zero_mul]
  · have hst : log (s:ℝ) ≤ w.middle := by linarith
    rw [hz' s hst, mul_zero]

theorem longLongMass_eq_zero (w : Window) (hw : 0 < w.transition)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β u : ℝ)
    (hN : 0 < N) (hβ : log (N:ℝ) ≤ β) (hcut : β ≤ u + 2*w.middle)
    (hQ : ∀ q ∈ Q, q.Prime ∧ u ≤ log (q:ℝ)) (hV : ∀ p ∈ V, p.Prime) :
    longLongMass w C Q V J N β = 0 := by
  unfold longLongMass
  apply div_eq_zero_iff.mpr
  left
  apply Finset.sum_eq_zero
  intro q hq
  apply Finset.sum_eq_zero
  intro r hr
  apply Finset.sum_eq_zero
  intro s hs
  rw [long_long_zero w hw J N q r s β u hN hβ hcut
    (hQ q hq).1 (hQ q hq).2 (hV r hr) (hV s hs), zero_mul]

/-- No budget hypothesis and no restriction to the first cell's cutoffs. -/
theorem pairMass_eq_broad_of_product_support (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β u : ℝ)
    (hN : 0 < N) (hβ : log (N:ℝ) ≤ β) (hcut : β ≤ u + 2*w.middle)
    (hQ : ∀ q ∈ Q, q.Prime ∧ u ≤ log (q:ℝ)) (hV : ∀ p ∈ V, p.Prime) :
    pairMass w C Q V J N β = broadMass w C Q V J N β := by
  rw [pairMass_eq_broad_sub_longLong w hw,
    longLongMass_eq_zero w hw.2.2.1 C Q V J N β u hN hβ hcut hQ hV, sub_zero]

/-- Without the cutoff condition one has an upper bound, not an equality. -/
theorem longLongMass_nonneg (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ)
    (J N : ℕ) (β : ℝ) (hβ : 0 < β) (hH : Section4.ConvertedMajorant.harmonic J ≤ β)
    (hC : ∀ q ∈ Q, 0 ≤ C q) :
    0 ≤ longLongMass w C Q V J N β := by
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro q hq
  apply Finset.sum_nonneg
  intro r _
  apply Finset.sum_nonneg
  intro s _
  exact mul_nonneg (mul_nonneg (mul_nonneg (clippedWeight_nonneg J hβ hH _)
    (asymmetricG_nonneg _ _ _ _ _)) (asymmetricG_nonneg _ _ _ _ _)) (hC q hq)

theorem pairMass_le_broad (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β : ℝ)
    (hβ : 0 < β) (hH : Section4.ConvertedMajorant.harmonic J ≤ β) (hC : ∀ q ∈ Q, 0 ≤ C q) :
    pairMass w C Q V J N β ≤ broadMass w C Q V J N β := by
  rw [pairMass_eq_broad_sub_longLong w hw]
  exact sub_le_self _ (longLongMass_nonneg w C Q V J N β hβ hH hC)

/-- The existing production five-group window is an instance, not a new source. -/
def firstWindow (i : Fin 5) : Window :=
  ⟨1/100, 1/100, run001Transition i, 61/4, run001Small i, run001Upper i⟩

theorem firstWindow_valid (i : Fin 5) : (firstWindow i).Valid := by
  exact ⟨by norm_num [firstWindow], by norm_num [firstWindow],
    (TripleDoubleRamp435.geometry i).1, (TripleDoubleRamp435.geometry i).2.1,
    (TripleDoubleRamp435.geometry i).2.2⟩

/-- Definitional connection back to the actual, already accepted groupMass. -/
theorem first_pairMass_eq_groupMass (C : ℕ → ℝ) (i : Fin 5) (J N : ℕ) :
    pairMass (firstWindow i) C (ownedQ N i) (retainedPrimeCarrier N i) J N (345/8) =
      groupMass C i J N := by
  rfl

/-- Restrict only real log support. Every original prime, coprimality and
N-dependent condition already present in V is retained by the filter. -/
def Window.effectiveCarrier (w : Window) (V : Finset ℕ) : Finset ℕ :=
  V.filter (fun p => w.lower - w.leftWidth ≤ log (p:ℝ) ∧
    log (p:ℝ) ≤ w.upper + w.rightWidth)

theorem effectiveCarrier_subset (w : Window) (V : Finset ℕ) :
    w.effectiveCarrier V ⊆ V := Finset.filter_subset _ _

theorem whole_zero_outside_effective (w : Window)
    (hl : 0 < w.leftWidth) (hr : 0 < w.rightWidth)
    (V : Finset ℕ) (p : ℕ) (hp : p ∈ V) (hout : p ∉ w.effectiveCarrier V) :
    w.whole p = 0 := by
  by_cases hlo : w.lower - w.leftWidth ≤ log (p:ℝ)
  · have hhi : w.upper + w.rightWidth < log (p:ℝ) := by
      by_contra! h
      exact hout (Finset.mem_filter.mpr ⟨hp, hlo, h⟩)
    exact asymmetricG_zero_right hr hhi.le
  · exact asymmetricG_zero_left hl (le_of_not_ge hlo)

/-- Exact finite support contraction; no positivity of C is required. -/
theorem broadMass_eq_effective (w : Window)
    (hl : 0 < w.leftWidth) (hr : 0 < w.rightWidth)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β : ℝ) :
    broadMass w C Q V J N β = broadMass w C Q (w.effectiveCarrier V) J N β := by
  unfold broadMass
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  calc
    _ = ∑ r ∈ w.effectiveCarrier V, ∑ s ∈ V,
        productWeight J N β q r s * w.whole r * w.whole s * C q := by
      symm
      apply Finset.sum_subset (effectiveCarrier_subset w V)
      intro r hrv hro
      apply Finset.sum_eq_zero
      intro s _
      rw [whole_zero_outside_effective w hl hr V r hrv hro]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      symm
      apply Finset.sum_subset (effectiveCarrier_subset w V)
      intro s hsv hso
      rw [whole_zero_outside_effective w hl hr V s hsv hso]
      ring

/-- The remainder stays explicit when the cubic cutoff does not hold. -/
theorem pairMass_eq_effective_sub_longLong (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β : ℝ) :
    pairMass w C Q V J N β =
      broadMass w C Q (w.effectiveCarrier V) J N β - longLongMass w C Q V J N β := by
  rw [pairMass_eq_broad_sub_longLong w hw,
    broadMass_eq_effective w hw.1 hw.2.1]

/-- Full complementary-ramp identity on the actual effective carrier. -/
theorem pairMass_eq_effective_of_product_support (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (J N : ℕ) (β u : ℝ)
    (hN : 0 < N) (hβ : log (N:ℝ) ≤ β) (hcut : β ≤ u + 2*w.middle)
    (hQ : ∀ q ∈ Q, q.Prime ∧ u ≤ log (q:ℝ)) (hV : ∀ p ∈ V, p.Prime) :
    pairMass w C Q V J N β = broadMass w C Q (w.effectiveCarrier V) J N β := by
  rw [pairMass_eq_effective_sub_longLong w hw,
    longLongMass_eq_zero w hw.2.2.1 C Q V J N β u hN hβ hcut hQ hV, sub_zero]

/-- The filtered carrier specializes to the accepted first-cell prime window,
including the lower and upper wings and all N-coprimality restrictions. -/
theorem first_effectiveCarrier_eq (N : ℕ) (i : Fin 5) :
    (firstWindow i).effectiveCarrier (retainedPrimeCarrier N i) =
      TripleDoubleRamp435.effectivePrimes N i := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hlo, hhi⟩
    rcases mem_primeWindow.mp hp with ⟨hpp, hpc, _, _⟩
    apply mem_primeWindow.mpr
    exact ⟨hpp, hpc, by simpa only [firstWindow] using hlo,
      by simpa only [firstWindow] using hhi⟩
  · intro hp
    have hc := TripleDoubleRamp435.effective_subset_carrier N i hp
    rcases mem_primeWindow.mp hp with ⟨_, _, hlo, hhi⟩
    apply Finset.mem_filter.mpr
    exact ⟨hc, by simpa only [firstWindow] using hlo,
      by simpa only [firstWindow] using hhi⟩

end
end Section4Integration.ParametricDoubleRamp

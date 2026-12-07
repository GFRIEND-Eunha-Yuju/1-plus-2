import Section4Integration.NumericSourceBridge

/-! Exact complementary-ramp algebra for the ACTUAL source weight selected by
Bool, including linear Wstar. No numerical budget is assumed or discharged.
The long-long remainder is retained: the quadratic product cutoff must not
be reused for the smoothed linear weight without a separate support proof. -/
namespace Section4Integration.SourceWeightDoubleRamp
open scoped BigOperators Classical
open Real Section4Integration.ParametricDoubleRamp
open Section4Integration.PrimeWindowPlateau
open Section4Integration.PrimeWindowRampContract
open Section4Integration.PaperNormalizedAssembly
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

def productWeight (quadratic : Bool) (J N : ℕ) (β δ c : ℝ)
    (q r s : ℕ) : ℝ :=
  PaperSignedSmoothing.productWeight quadratic J N β δ c (q, r, s)

@[simp] theorem productWeight_true (J N : ℕ) (β δ c : ℝ) (q r s : ℕ) :
    productWeight true J N β δ c q r s =
      ParametricDoubleRamp.productWeight J N β q r s := rfl

@[simp] theorem productWeight_false (J N : ℕ) (β δ c : ℝ) (q r s : ℕ) :
    productWeight false J N β δ c q r s =
      Section4.TriangularMajorant.Wstar δ c J (((q*r*s:ℕ):ℝ)/(N:ℝ)) := rfl

theorem productWeight_nonneg (quadratic : Bool) (J N : ℕ) {β δ c : ℝ}
    (hδ : 0 < δ) (hv : PaperSignedSmoothing.KernelValid quadratic J β c)
    (q r s : ℕ) : 0 ≤ productWeight quadratic J N β δ c q r s :=
  PaperSignedSmoothing.productWeight_nonneg quadratic J N hδ hv (q, r, s)

theorem productWeight_swap (quadratic : Bool) (J N : ℕ) (β δ c : ℝ) (q r s : ℕ) :
    productWeight quadratic J N β δ c q r s =
      productWeight quadratic J N β δ c q s r := by
  have h : q * r * s = q * s * r := by ring
  simp only [productWeight, PaperSignedSmoothing.productWeight, h]

def pairWeight (w : Window) (quadratic : Bool) (J N : ℕ) (β δ c : ℝ) (q r s : ℕ) : ℝ :=
  productWeight quadratic J N β δ c q r s * w.short r * w.short s / 4 +
  productWeight quadratic J N β δ c q r s * w.short r * w.long s / 2

def pairMass (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ) (quadratic : Bool) (J N : ℕ) (β δ c : ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V, pairWeight w quadratic J N β δ c q r s * C q

def broadMass (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ) (quadratic : Bool) (J N : ℕ) (β δ c : ℝ) : ℝ :=
  (∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V,
    productWeight quadratic J N β δ c q r s * w.whole r * w.whole s * C q) / 4

def longLongMass (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ) (quadratic : Bool) (J N : ℕ) (β δ c : ℝ) : ℝ :=
  (∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V,
    productWeight quadratic J N β δ c q r s * w.long r * w.long s * C q) / 4

/-- The long-long term is explicit; it is not silently dropped. -/
theorem symmetrized_pair_with_remainder (w : Window) (hw : w.Valid)
    (quadratic : Bool) (J N : ℕ) (β δ c : ℝ) (q r s : ℕ) :
    pairWeight w quadratic J N β δ c q r s + pairWeight w quadratic J N β δ c q s r =
      (productWeight quadratic J N β δ c q r s * w.whole r * w.whole s -
       productWeight quadratic J N β δ c q r s * w.long r * w.long s) / 2 := by
  rw [← short_add_long w hw r, ← short_add_long w hw s]
  unfold pairWeight
  rw [← productWeight_swap quadratic J N β δ c q r s]
  ring

/-- Exact finite identity for any symmetric r,s carrier and q-only correction. -/
theorem pairMass_eq_broad_sub_longLong (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (quadratic : Bool) (J N : ℕ) (β δ c : ℝ) :
    pairMass w C Q V quadratic J N β δ c = broadMass w C Q V quadratic J N β δ c - longLongMass w C Q V quadratic J N β δ c := by
  have hp :
      (∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V,
        (pairWeight w quadratic J N β δ c q r s * C q + pairWeight w quadratic J N β δ c q s r * C q)) =
      ∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V,
        (productWeight quadratic J N β δ c q r s * w.whole r * w.whole s -
         productWeight quadratic J N β δ c q r s * w.long r * w.long s) * C q / 2 := by
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    rw [← add_mul, symmetrized_pair_with_remainder w hw]
    ring
  have hswap :
      (∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V, pairWeight w quadratic J N β δ c q s r * C q) =
        pairMass w C Q V quadratic J N β δ c := by
    unfold pairMass
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_comm]
  simp only [sub_mul, sub_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div] at hp
  rw [hswap] at hp
  change pairMass w C Q V quadratic J N β δ c + pairMass w C Q V quadratic J N β δ c = _ at hp
  unfold broadMass longLongMass
  linarith

/-- Exact finite support contraction; no positivity of C is required. -/
theorem broadMass_eq_effective (w : Window)
    (hl : 0 < w.leftWidth) (hr : 0 < w.rightWidth)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (quadratic : Bool) (J N : ℕ) (β δ c : ℝ) :
    broadMass w C Q V quadratic J N β δ c = broadMass w C Q (w.effectiveCarrier V) quadratic J N β δ c := by
  unfold broadMass
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  calc
    _ = ∑ r ∈ w.effectiveCarrier V, ∑ s ∈ V,
        productWeight quadratic J N β δ c q r s * w.whole r * w.whole s * C q := by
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
    (C : ℕ → ℝ) (Q V : Finset ℕ) (quadratic : Bool) (J N : ℕ) (β δ c : ℝ) :
    pairMass w C Q V quadratic J N β δ c =
      broadMass w C Q (w.effectiveCarrier V) quadratic J N β δ c - longLongMass w C Q V quadratic J N β δ c := by
  rw [pairMass_eq_broad_sub_longLong w hw,
    broadMass_eq_effective w hw.1 hw.2.1]


/-- The sign condition applies to the principal coefficient C, not to each
signed sieve lambda. All actual source-kernel conditions are explicit. -/
theorem longLongMass_nonneg (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ)
    (quadratic : Bool) (J N : ℕ) {β δ c : ℝ}
    (hδ : 0 < δ) (hv : PaperSignedSmoothing.KernelValid quadratic J β c)
    (hC : ∀ q ∈ Q, 0 ≤ C q) :
    0 ≤ longLongMass w C Q V quadratic J N β δ c := by
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro q hq
  apply Finset.sum_nonneg
  intro r _
  apply Finset.sum_nonneg
  intro s _
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (productWeight_nonneg quadratic J N hδ hv q r s)
    (asymmetricG_nonneg _ _ _ _ _)) (asymmetricG_nonneg _ _ _ _ _)) (hC q hq)

theorem pairMass_le_broad (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (quadratic : Bool) (J N : ℕ) {β δ c : ℝ}
    (hδ : 0 < δ) (hv : PaperSignedSmoothing.KernelValid quadratic J β c)
    (hC : ∀ q ∈ Q, 0 ≤ C q) :
    pairMass w C Q V quadratic J N β δ c ≤ broadMass w C Q V quadratic J N β δ c := by
  rw [pairMass_eq_broad_sub_longLong w hw]
  exact sub_le_self _ (longLongMass_nonneg w C Q V quadratic J N hδ hv hC)

/-- Exact specialization, rather than a renamed quadratic kernel. -/
@[simp] theorem pairMass_true (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ)
    (J N : ℕ) (β δ c : ℝ) :
    pairMass w C Q V true J N β δ c = ParametricDoubleRamp.pairMass w C Q V J N β := rfl

@[simp] theorem broadMass_true (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ)
    (J N : ℕ) (β δ c : ℝ) :
    broadMass w C Q V true J N β δ c = ParametricDoubleRamp.broadMass w C Q V J N β := rfl

@[simp] theorem longLongMass_true (w : Window) (C : ℕ → ℝ) (Q V : Finset ℕ)
    (J N : ℕ) (β δ c : ℝ) :
    longLongMass w C Q V true J N β δ c = ParametricDoubleRamp.longLongMass w C Q V J N β := rfl

/-- Normalization uses the same weight selector for the actual kernel and
source main mass: 6 for quadratic, 2 for linear, always log N/N. -/
theorem normalized_pairMass_eq_effective_sub_longLong (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (quadratic : Bool) (J N : ℕ) (β δ c : ℝ) :
    normalizedGroup quadratic N (pairMass w C Q V quadratic J N β δ c) =
      normalizedGroup quadratic N (broadMass w C Q (w.effectiveCarrier V) quadratic J N β δ c) -
      normalizedGroup quadratic N (longLongMass w C Q V quadratic J N β δ c) := by
  rw [pairMass_eq_effective_sub_longLong w hw, NumericSourceBridge.normalizedGroup_sub]

/-- Both source weights admit this upper bound; the linear remainder is only
removed by its proved nonnegativity, never asserted to vanish. -/
theorem normalized_pairMass_le_effective (w : Window) (hw : w.Valid)
    (C : ℕ → ℝ) (Q V : Finset ℕ) (quadratic : Bool) (J N : ℕ) {β δ c : ℝ}
    (hδ : 0 < δ) (hv : PaperSignedSmoothing.KernelValid quadratic J β c)
    (hC : ∀ q ∈ Q, 0 ≤ C q) :
    normalizedGroup quadratic N (pairMass w C Q V quadratic J N β δ c) ≤
      normalizedGroup quadratic N
        (broadMass w C Q (w.effectiveCarrier V) quadratic J N β δ c) := by
  rw [normalized_pairMass_eq_effective_sub_longLong w hw]
  exact sub_le_self _ (normalizedGroup_nonneg quadratic N
    (longLongMass_nonneg w C Q V quadratic J N hδ hv hC))

end
end Section4Integration.SourceWeightDoubleRamp

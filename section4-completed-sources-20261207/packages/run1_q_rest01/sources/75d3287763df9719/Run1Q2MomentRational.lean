import Section4Integration.Run1FiniteMeans
import FirstCellQMomentCertificates
import TripleScalarExpr435

/-! Original Run1 cell 1, q group index 2: rational finite-moment certificates.
Every bound applies to any subset of the actual coprime ownedQ column, hence
also to exceptional-prime singletons. No source window or LCM gate is changed.
The accepted reciprocal prime bins are imported, never recomputed here. -/
namespace Section4Integration.Run1Q2MomentRational
open Real TripleScalarGrid435
open Section4.IntervalArithmetic Section4Integration.PrimeMomentRounding
open Section4Integration.Run1CharacterParameters Section4Integration.Run1OwnedGroups
open Section4Integration.Run1FiniteMeans Section4.Strategy
open FirstCellQMomentCertificates FirstCellPrimitiveMoments FirstCellSharpSpacing
open FirstCellCharacterAverage ChenSections.SharedWindows Section4.WeightedConvertedTriple
open Section4Integration.TripleReciprocalBins
open scoped BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem qLeft_value : qLeft (1:Fin 16) (2:Fin 5) = (567/64:ℚ) := by
  norm_num [qLeft, cut64, base64, top64, strategy, entry, strategyRun001]

theorem qRight_value : qRight (1:Fin 16) (2:Fin 5) = (689/64:ℚ) := by
  norm_num [qRight, cut64, base64, top64, strategy, entry, strategyRun001]

theorem ownedQ_subset_bins (N : ℕ) :
    ownedQ N (1:Fin 16) (2:Fin 5) ⊆ primeBinUnion 284 345 := by
  intro p hp
  have h := mem_ownedQ.mp hp
  rw [qLeft_value, qRight_value] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hp0 : (0:ℝ) < p := by exact_mod_cast h.1.pos
  have hlo : exp ((283:ℝ)/32) < (p:ℝ) := by
    calc
      _ ≤ exp ((567:ℝ)/64) := exp_le_exp.mpr (by norm_num)
      _ < exp (log (p:ℝ)) := exp_lt_exp.mpr h.2.2.1
      _ = _ := exp_log hp0
  have hhi : (p:ℝ) ≤ exp ((345:ℝ)/32) := by
    calc
      _ = exp (log (p:ℝ)) := (exp_log hp0).symm
      _ ≤ exp ((689:ℝ)/64) := exp_le_exp.mpr h.2.2.2
      _ ≤ _ := exp_le_exp.mpr (by norm_num)
  obtain ⟨j,hj,hp⟩ := exists_primeBin h.1 hlo hhi
  exact Finset.mem_biUnion.mpr ⟨j,hj,hp⟩

def diagonalNumerator : ℕ := ∑ j ∈ Finset.Icc 284 345, candidateUpper j

noncomputable def diagonalCeiling : ℝ := (diagonalNumerator:ℝ)/(scale:ℝ)

theorem actual_diagonal_le (N : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) (2:Fin 5)) :
    diagonalMoment Q (fun _ => (1:ℂ)) ≤ diagonalCeiling := by
  simp only [diagonalMoment, norm_one, one_pow, one_div]
  calc
    _ ≤ ∑ p ∈ primeBinUnion 284 345, (p:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (hQ.trans (ownedQ_subset_bins N))
        (by intros; positivity)
    _ = ∑ j ∈ Finset.Icc 284 345, reciprocalBin j := by
      rw [sum_primeBinUnion]
      simp only [reciprocalBin, one_div]
    _ ≤ ∑ j ∈ Finset.Icc 284 345, (candidateUpper j:ℝ)/(scale:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_Icc.mp hj
      exact actual_q_upper (by omega) (by omega)
    _ = diagonalCeiling := by
      simp [diagonalCeiling, diagonalNumerator, Nat.cast_sum, Finset.sum_div]

noncomputable def companionCeiling : ℝ :=
  ∑ j ∈ Finset.Icc 284 345,
    companionBinCap (exp ((689:ℝ)/64)) j * ((candidateUpper j:ℝ)/(scale:ℝ))

theorem actual_companion_le (N : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) (2:Fin 5)) :
    companionSpacing Q (exp ((689:ℝ)/64)) ≤ companionCeiling := by
  unfold companionSpacing
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ Q, max 0 (2*(sqrt (exp ((689:ℝ)/64))/sqrt (p:ℝ)-1)) :=
      Finset.sum_le_sum (by intros; exact le_max_right _ _)
    _ ≤ ∑ p ∈ primeBinUnion 284 345,
        max 0 (2*(sqrt (exp ((689:ℝ)/64))/sqrt (p:ℝ)-1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (hQ.trans (ownedQ_subset_bins N))
        (by intros; exact le_max_left _ _)
    _ = ∑ j ∈ Finset.Icc 284 345, ∑ p ∈ primeBin j,
        max 0 (2*(sqrt (exp ((689:ℝ)/64))/sqrt (p:ℝ)-1)) := by
      rw [sum_primeBinUnion]
    _ ≤ ∑ j ∈ Finset.Icc 284 345,
        companionBinCap (exp ((689:ℝ)/64)) j * reciprocalBin j := by
      apply Finset.sum_le_sum
      intro j _
      rw [reciprocalBin, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      simpa only [one_div] using companion_point_le (exp ((689:ℝ)/64)) hp
    _ ≤ companionCeiling := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_Icc.mp hj
      exact mul_le_mul_of_nonneg_left (actual_q_upper (by omega) (by omega))
        (companionBinCap_nonneg _ _)

def companionExpr (j : ℕ) : Expr :=
  .mul (.mul (.rat 2) (.maximum (.rat 0)
    (.sub (.exponential (34450+100*(j:ℤ)))
      (.exponential (200*((j-1:ℕ):ℤ))))))
    (.rat ((candidateUpper j:ℚ)/(scale:ℚ)))

private theorem sqrt_exp_eq (x : ℝ) : sqrt (exp x) = exp (x/2) := by
  have h : exp x = (exp (x/2))^2 := by rw [← exp_nat_mul]; congr 1; norm_num; ring
  rw [h, sqrt_sq (exp_nonneg _)]

theorem companionExpr_value (j : ℕ) :
    (companionExpr j).value = companionBinCap (exp ((689:ℝ)/64)) j *
      ((candidateUpper j:ℝ)/(scale:ℝ)) := by
  simp only [companionExpr, Expr.value, companionBinCap,
    Rat.cast_ofNat, Rat.cast_zero, Rat.cast_div, Rat.cast_natCast]
  rw [sqrt_exp_eq, sqrt_exp_eq, ← exp_add]
  congr 3
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

def companionGrid : GridInterval :=
  ⟨∑ j ∈ Finset.Icc 284 345, (companionExpr j).grid.lo,
   ∑ j ∈ Finset.Icc 284 345, (companionExpr j).grid.hi⟩

theorem companionGrid_sound : GridEncloses precision companionGrid companionCeiling := by
  apply (grid_encloses_iff precision_pos _ _).2
  constructor
  · simp only [companionGrid, Int.cast_sum, companionCeiling, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    simpa only [companionExpr_value] using
      ((grid_encloses_iff precision_pos _ _).1 (Expr.sound (companionExpr j))).1
  · simp only [companionGrid, Int.cast_sum, companionCeiling, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    simpa only [companionExpr_value] using
      ((grid_encloses_iff precision_pos _ _).1 (Expr.sound (companionExpr j))).2

def spanExpr : Expr := .sub (.exponential 68900) (.exponential 56700)

theorem spanExpr_value : spanExpr.value = exp ((689:ℝ)/64)-exp ((567:ℝ)/64) := by
  norm_num [spanExpr, Expr.value]

/-- Twelve-decimal diagonal upper bound, checked against the imported literal bins. -/
def diagonalUpper : ℚ := 197020802072/10^12
/-- Six-decimal companion upper bound at the true, unrounded endpoint exp(689/64). -/
def companionUpper : ℚ := 3952208354/10^6
/-- Outward integer bound for exp(689/64)-exp(567/64). -/
def spanUpper : ℚ := 40325

theorem diagonal_check : diagonalNumerator * 10^12 ≤ 197020802072 * scale := by
  decide +kernel

theorem companion_check : companionGrid.hi ≤ 3952208354 * 10^18 := by
  decide +kernel

theorem span_check : spanExpr.grid.hi ≤ 40325 * 10^24 := by
  decide +kernel

theorem diagonalCeiling_le_rational : diagonalCeiling ≤ (diagonalUpper:ℝ) := by
  change (diagonalNumerator:ℝ)/(scale:ℝ) ≤ ((197020802072/10^12:ℚ):ℝ)
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow]
  apply (div_le_div_iff₀ (by norm_num [scale]) (by norm_num)).mpr
  have h : (diagonalNumerator:ℝ) * 10^12 ≤ (197020802072:ℝ) * scale := by
    exact_mod_cast diagonal_check
  norm_num at h ⊢
  linarith

theorem companionCeiling_le_rational : companionCeiling ≤ (companionUpper:ℝ) := by
  calc
    companionCeiling ≤ (companionGrid.hi:ℝ)/(precision:ℝ) := companionGrid_sound.2
    _ ≤ ((3952208354 * 10^18:ℤ):ℝ)/(precision:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast companion_check)
        (by exact_mod_cast precision_pos.le)
    _ = (companionUpper:ℝ) := by norm_num [precision, companionUpper]

theorem span_le_rational : exp ((689:ℝ)/64)-exp ((567:ℝ)/64) ≤ (spanUpper:ℝ) := by
  calc
    _ = spanExpr.value := spanExpr_value.symm
    _ ≤ (spanExpr.grid.hi:ℝ)/(precision:ℝ) := (Expr.sound _).2
    _ ≤ ((40325 * 10^24:ℤ):ℝ)/(precision:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast span_check)
        (by exact_mod_cast precision_pos.le)
    _ = (spanUpper:ℝ) := by norm_num [precision, spanUpper]

/-- The actual coprime q support is retained. No moment estimate is an input. -/
theorem actual_diagonal_le_rational (N : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) (2:Fin 5)) :
    diagonalMoment Q (fun _ => (1:ℂ)) ≤ (diagonalUpper:ℝ) :=
  (actual_diagonal_le N Q hQ).trans diagonalCeiling_le_rational

theorem actual_companion_le_rational (N : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) (2:Fin 5)) :
    companionSpacing Q (exp ((qRight (1:Fin 16) (2:Fin 5):ℚ):ℝ)) ≤
      (companionUpper:ℝ) := by
  rw [qRight_value]
  norm_num only [Rat.cast_div, Rat.cast_ofNat]
  exact (actual_companion_le N Q hQ).trans companionCeiling_le_rational

/-- The original all-character/primitive-character minimum, not an L1 replacement. -/
noncomputable def rationalCeiling (f : ℕ) : ℝ :=
  min ((diagonalUpper:ℝ)+(companionUpper:ℝ)/f)
    ((diagonalUpper:ℝ)*density f +
      min ((diagonalUpper:ℝ)*(spanUpper:ℝ)/2) (companionUpper:ℝ)*correction f)

theorem actual_ceiling_le_rational (N : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) (2:Fin 5)) (f : ℕ) :
    ceiling (qWindow N 1 2 Q hQ) f ≤ rationalCeiling f := by
  have hD := actual_diagonal_le_rational N Q hQ
  have hC := actual_companion_le_rational N Q hQ
  have hspan : (0:ℝ) ≤ exp ((689:ℝ)/64)-exp ((567:ℝ)/64) :=
    sub_nonneg.mpr (exp_le_exp.mpr (by norm_num))
  have hDup : (0:ℝ) ≤ (diagonalUpper:ℝ) := by norm_num [diagonalUpper]
  unfold ceiling rationalCeiling
  dsimp only [qWindow]
  apply min_le_min
  · exact add_le_add hD (div_le_div_of_nonneg_right hC (Nat.cast_nonneg f))
  · apply add_le_add (mul_le_mul_of_nonneg_right hD (density_nonneg f))
    apply mul_le_mul_of_nonneg_right _ (correction_nonneg f)
    apply min_le_min _ hC
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
    rw [qLeft_value, qRight_value]
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right hD hspan).trans
      (mul_le_mul_of_nonneg_left span_le_rational hDup)

theorem actual_variance_le_rational (N : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) (2:Fin 5)) (f : ℕ) :
    variance (qWindow N 1 2 Q hQ) f ≤ (f.totient:ℝ)*rationalCeiling f :=
  mul_le_mul_of_nonneg_left (actual_ceiling_le_rational N Q hQ f) (Nat.cast_nonneg _)

/-- Direct bound for the true primitive-character mean; conductor hypotheses are
algebraic membership properties, not numerical or analytic budgets. -/
theorem actual_primitive_mean_le_rational (N : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (1:Fin 16) (2:Fin 5))
    {f : ℕ} (hf : 0<f) (hs : Squarefree f) (ho : Odd f) (t : ℝ) :
    (∑ ψ ∈ conductorFibre f,
      ‖weightedThirdColumn Q (fun _ => (1:ℂ)) ψ t‖^2) / f.totient ≤
        rationalCeiling f :=
  (primitive_mean_le (qWindow N 1 2 Q hQ) hf hs ho t).trans
    (actual_ceiling_le_rational N Q hQ f)

end Section4Integration.Run1Q2MomentRational

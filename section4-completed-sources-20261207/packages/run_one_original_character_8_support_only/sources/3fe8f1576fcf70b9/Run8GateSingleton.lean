import FirstCellCharacterAverage

/-! A source-column estimate for nonempty exceptional prime gates.
The q-divisible conductor branch is exactly zero. The other branch keeps
its actual singleton and pays its cardinality/sqrt(q) first-moment cost.
No original cell allowance or cutoff is changed, and no total budget is
asserted by this module. -/
namespace Section4Integration.Run8GateSingleton
open Section4 Section4.WeightedConvertedTriple Section4.ConvertedTripleIntegral
open Section4.PlateauImprimitive Section4.ShortWindow FirstCellCharacterAverage
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The actual singleton column vanishes on nonunit conductors. -/
theorem column_eq_zero_of_not_coprime {d q : ℕ}
    (χ : DirichletCharacter ℂ d) (h : ¬q.Coprime d) (t : ℝ) :
    weightedThirdColumn {q} (fun _ => 1) χ t = 0 := by
  simp only [weightedThirdColumn, Finset.sum_singleton, one_mul,
    character_nat_eq_zero χ h, zero_mul]

theorem column_eq_zero_of_prime_dvd {d q : ℕ}
    (χ : DirichletCharacter ℂ d) (hq : q.Prime) (hqd : q ∣ d) (t : ℝ) :
    weightedThirdColumn {q} (fun _ => 1) χ t = 0 := by
  apply column_eq_zero_of_not_coprime χ ?_ t
  intro hc
  have h1 : q ∣ 1 := by
    simpa only [hc.gcd_eq_one] using (Nat.dvd_gcd (dvd_refl q) hqd)
  exact hq.ne_one (Nat.dvd_one.mp h1)

/-- No whole-Q variance is charged to a singleton gate. -/
theorem column_norm_le {d q : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hq : 0 < q) (t : ℝ) :
    ‖weightedThirdColumn {q} (fun _ => 1) χ t‖ ≤
      Real.sqrt ((q : ℝ)⁻¹) := by
  have hm : ‖criticalMonomial q t‖ = Real.sqrt ((q : ℝ)⁻¹) := by
    rw [← criticalMonomial_norm_sq hq t, Real.sqrt_sq (norm_nonneg _)]
  simp only [weightedThirdColumn, Finset.sum_singleton, one_mul, norm_mul]
  calc
    _ ≤ 1 * ‖criticalMonomial q t‖ :=
      mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _)
        (norm_nonneg _)
    _ = _ := by rw [one_mul, hm]

/-- A first-moment bound for any actual finite character fibre. -/
theorem first_moment_le {d q : ℕ} [NeZero d]
    (F : Finset (DirichletCharacter ℂ d)) (hq : 0 < q) (t : ℝ) :
    (∑ χ ∈ F, ‖weightedThirdColumn {q} (fun _ => 1) χ t‖) ≤
      (F.card : ℝ) * Real.sqrt ((q : ℝ)⁻¹) := by
  calc
    _ ≤ ∑ _χ ∈ F, Real.sqrt ((q : ℝ)⁻¹) :=
      Finset.sum_le_sum (fun χ _ => column_norm_le χ hq t)
    _ = _ := by simp

/-- Keep the zero gate branch as a proved identity, not a deleted term. -/
theorem first_moment_eq_zero_of_prime_dvd {d q : ℕ}
    (F : Finset (DirichletCharacter ℂ d)) (hq : q.Prime) (hqd : q ∣ d) (t : ℝ) :
    (∑ χ ∈ F, ‖weightedThirdColumn {q} (fun _ => 1) χ t‖) = 0 := by
  apply Finset.sum_eq_zero
  intro χ _
  rw [column_eq_zero_of_prime_dvd χ hq hqd t, norm_zero]


/-- The singleton factor multiplies the square of the actual retained column.
This is the form used by the source tensor-integrand bound; its envelope
premise is explicit and is not a new numerical assumption. -/
theorem squared_column_first_moment_le {d q : ℕ} [NeZero d]
    (F : Finset (DirichletCharacter ℂ d)) (R : Finset ℕ) (w : ℕ → ℂ)
    (hq : 0 < q) (t E : ℝ)
    (hR : ∀ χ ∈ F, ‖weightedThirdColumn R w χ t‖ ≤ E) :
    (∑ χ ∈ F, ‖weightedThirdColumn {q} (fun _ => 1) χ t‖ *
      ‖weightedThirdColumn R w χ t‖ ^ 2) ≤
        ((F.card : ℝ) * Real.sqrt ((q : ℝ)⁻¹)) * E ^ 2 := by
  calc
    _ ≤ ∑ χ ∈ F, ‖weightedThirdColumn {q} (fun _ => 1) χ t‖ * E ^ 2 := by
      apply Finset.sum_le_sum
      intro χ hχ
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hR χ hχ) 2) (norm_nonneg _)
    _ = (∑ χ ∈ F, ‖weightedThirdColumn {q} (fun _ => 1) χ t‖) * E ^ 2 := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (first_moment_le F hq t) (sq_nonneg E)

/-- Keep the q-divisible LCM preimage as a proved zero tensor factor. -/
theorem squared_column_first_moment_eq_zero_of_prime_dvd {d q : ℕ}
    (F : Finset (DirichletCharacter ℂ d)) (R : Finset ℕ) (w : ℕ → ℂ)
    (hq : q.Prime) (hqd : q ∣ d) (t : ℝ) :
    (∑ χ ∈ F, ‖weightedThirdColumn {q} (fun _ => 1) χ t‖ *
      ‖weightedThirdColumn R w χ t‖ ^ 2) = 0 := by
  apply Finset.sum_eq_zero
  intro χ _
  rw [column_eq_zero_of_prime_dvd χ hq hqd t, norm_zero, zero_mul]

end
end Section4Integration.Run8GateSingleton

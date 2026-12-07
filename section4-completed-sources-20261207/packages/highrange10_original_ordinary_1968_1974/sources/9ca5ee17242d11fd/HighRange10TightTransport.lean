import Section4Integration.HighRange10TightFee

/-! New transport of the actual linear source with the proved log N / 1000000 remainder.
This transports HighRange10.Tight.primitiveFee_le_reserved through the lower
and upper Rosser weights, all-N prime deletion, half-middle bins and complete
cell expression. It does NOT assert a numerical paperCell certificate.
No slope improvement, new budget, or character reweighting is assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
namespace Section4Integration.HighRange10.Tight
open scoped BigOperators Classical
open Section4 Complex ChenSections
open Section4.FiniteRosser Section4.RosserArithmetic Section4.RosserLocalDensity
open Section4.RosserDensityGap Section4.RosserLogBins
open Section4.OrdinaryLowerGapComparison Section4.OrdinaryLowerParametric
open Section4Integration.OrdinaryAPBridge Section4Integration.OrdinaryProgressions
open Section4Integration.OrdinaryCorrections Section4Integration.Linear80Family
open Section4.RemovedPrimePowers Section4.OrdinaryLowerMain
open Section4 Section4.FiniteRosser Section4.RosserArithmetic
open Section4.RosserLogBins Section4.RosserLocalDensity Section4.RosserDensityGap
open Section4.OrdinaryLowerParametric Section4.OrdinaryLowerGapComparison
open Section4.OrdinaryLowerMain Section4.RemovedPrimePowers
open Section4Integration.OrdinaryCorrections Section4Integration.Linear80Source
open Section4.RosserLocalDensity Section4.RosserLocalDensityOrdinary
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryRosserBridge
open Section4Integration.Linear80Source Section4Integration.Linear80FullTable
open Section4.RosserLocalDensity Section4.RosserDensityGap Section4.RosserBinGap
open Section4.RosserLogBins Section4.OrdinaryLowerGapComparison
open Section4.OrdinaryLowerParametric
open Section4Integration.Linear80Upper
open Section4.RosserLocalDensity Section4.RosserDensityGap Section4.RosserLogBins
open Section4Integration.OrdinaryProgressions Section4Integration.Linear80Upper
open Section4Integration.Linear80Middle Section4Integration.LinearHighPrimeBins
open Section4Integration.WeightedCompanionHarmonic Section4Integration.WeightedCompanionSpacing
open Section4Integration.TaperedCoefficients Section4Integration.PrimeWindowPlateau
open Section4.OrdinaryLowerMain
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryAPBridge
open Section4Integration.Linear80FullTable Section4Integration.Linear80Upper
open Section4Integration.Linear80Middle Section4Integration.Linear80MiddleBins
open Section4Integration.LinearHighCorrections Section4Integration.WeightedCompanionHarmonic
open Section4Integration.Linear80MiddleBins Section4Integration.Linear80CellEnvelope
noncomputable section


/-- Reserved-coefficient transport of Linear80Source.lean:sourceA_le_paper. -/
theorem sourceA_le_reserved {N d : ℕ} [NeZero d]
    (hN : 0 < N) (hlo : 42.83 ≤ Real.log (N:ℝ)) (hd : Odd d)
    (hcop : N.Coprime d)
    (hlevel : Real.log (d:ℝ) ≤ (3/5:ℝ)*Real.log (N:ℝ)) :
    |sourceA false N d - ((N:ℝ)/2)/d.totient| ≤ Real.sqrt N *
      (max (3127/500:ℝ) ((43/80:ℝ)*Real.log d) + (Real.log (N:ℝ)/1000000)) := by
  have h := abs_sourceA_sub_main_le_primitiveResiduals false hN d hcop
  rw [← primitiveFee_eq] at h
  simpa only [mainMass, Bool.false_eq_true, ↓reduceIte] using
    h.trans (primitiveFee_le_reserved hN hlo hd hlevel)

/-- Reserved-coefficient transport of Linear80Source.lean:lowerFee_le_paper. -/
theorem lowerFee_le_reserved {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (h : ℝ) (hh : 0 < h) (k : ℕ)
    (hlevel : h*k ≤ (3/5:ℝ)*Real.log (N:ℝ)) (ps : List ℕ)
    (hnd : ps.Nodup) (hp : PrimeTable ps) (ho : ∀ p ∈ ps, Odd p) :
    lowerFee false N (logCost h) k ps ≤
      absoluteCount (logCost h) k ps * Real.sqrt N *
        (max (3127/500:ℝ) ((43/80:ℝ)*(h*k)) + (Real.log (N:ℝ)/1000000)) := by
  unfold lowerFee absoluteCount
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  by_cases hz : lambda (logCost h) false k ps d = 0
  · simp only [hz, Int.cast_zero, abs_zero, zero_mul, le_refl]
  · have hdpos := (divisorSet_spec hnd hp hd).1
    let : NeZero d := ⟨hdpos.ne'⟩
    have hdodd : Odd d := by
      obtain ⟨ds, hs, rfl⟩ := mem_divisorSet.mp hd
      exact odd_prod_of_members (fun p hp' => ho p (hs.subset hp'))
    have hl := lambda_log_support hnd hp (logCost h) false k d h hh.le
      (fun p _ => log_le_cost h hh p) hz
    have hf := primitiveFee_le_reserved hN hlo hdodd (hl.trans hlevel)
    have hmax : max (3127/500:ℝ) ((43/80:ℝ)*Real.log d) ≤
        max (3127/500:ℝ) ((43/80:ℝ)*(h*k)) := by
      exact max_le_max le_rfl (mul_le_mul_of_nonneg_left hl (by norm_num))
    have hu := hf.trans (mul_le_mul_of_nonneg_left
      (show max (3127/500:ℝ) ((43/80:ℝ)*Real.log d) + (Real.log (N:ℝ)/1000000) ≤
        max (3127/500:ℝ) ((43/80:ℝ)*(h*k)) + (Real.log (N:ℝ)/1000000) by linarith) (Real.sqrt_nonneg _))
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hu (abs_nonneg (lambda (logCost h) false k ps d : ℝ))

/-- Reserved-coefficient transport of Linear80Source.lean:complete_lowerFee_le_paper. -/
theorem complete_lowerFee_le_reserved {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (h : ℝ) (hh : 0 < h) (top k : ℕ)
    (hlevel : h*k ≤ (3/5:ℝ)*Real.log (N:ℝ)) :
    lowerFee false N (logCost h) k (completePrimes N h top) ≤
      absoluteCount (logCost h) k (completePrimes N h top) * Real.sqrt N *
        (max (3127/500:ℝ) ((43/80:ℝ)*(h*k)) + (Real.log (N:ℝ)/1000000)) := by
  apply lowerFee_le_reserved hN hlo h hh k hlevel _
    (completePrimes_nodup N h top) (complete_prime N h top)
  intro p hp
  obtain ⟨hp, h3, _⟩ := (mem_completePrimes N h top p).mp hp
  exact hp.odd_of_ne_two (by omega)

/-- Reserved-coefficient transport of Linear80Source.lean:ordinary_lower_paper. -/
theorem ordinary_lower_reserved {N : ℕ} (hN : 0 < N) (he : Even N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (h : ℝ) (hh : 0 < h) (top k : ℕ)
    (hk : top ≤ k) (hlevel : h*k ≤ (3/5:ℝ)*Real.log (N:ℝ)) (y : ℝ) :
    1-normalizedGap (logCost h) fullDensity false k (completeOddPrimes h top) -
      (absoluteCount (logCost h) k (completePrimes N h top) * Real.sqrt N *
          (max (3127/500:ℝ) ((43/80:ℝ)*(h*k)) + (Real.log (N:ℝ)/1000000)) +
        middleDebit false N (Real.exp (h*top)) y + squareDebit false N (Real.exp (h*top)) +
        deletionLoss false N) / normalizingMass false N (Real.exp (h*top)) ≤
    ordinaryPrimeSum false N (Real.exp (h*top)) y /
      normalizingMass false N (Real.exp (h*top)) := by
  have hm := normalizingMass_pos false hN (Real.exp (h*top))
  have hs := lower_with_primitive_fee false N hN (Real.exp (h*top))
    (completePrimes N h top) (completePrimes_nodup N h top) (complete_prime N h top)
    (completePrimes_toFinset N h top) (complete_avoid N h top) (logCost h)
    (complete_ordered N h hh top) k
    (fun p hp => (complete_cost_le N h hh top p hp).trans hk)
  have hp := mul_le_mul_of_nonneg_left (complete_principal_lower N h hh top k hk)
    (show 0 ≤ mainMass false N by simp only [mainMass]; positivity)
  have hn : mainMass false N * Section4.eulerProduct N (Real.exp (h*top)) =
      normalizingMass false N (Real.exp (h*top)) := rfl
  rw [← mul_assoc, hn] at hp
  have hf := complete_lowerFee_le_reserved hN hlo h hh top k hlevel
  have hr := ordinaryPrimeSum_ge_raw_sub_deletion false hN he (Real.exp (h*top)) y
  rw [rawScore_eq_siftedA false he] at hr
  apply (le_div_iff₀ hm).mpr
  rw [sub_mul, div_mul_cancel₀ _ hm.ne']
  dsimp only [middleDebit, squareDebit]
  nlinarith only [hs, hp, hf, hr]

/-- Reserved-coefficient transport of Linear80FullTable.lean:complete_lowerFee_le_full. -/
theorem complete_lowerFee_le_full {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (h : ℝ) (hh : 0 < h) (top k : ℕ)
    (hlevel : h*k ≤ (3/5:ℝ)*Real.log (N:ℝ)) :
    lowerFee false N (logCost h) k (completePrimes N h top) ≤
      absoluteCount (logCost h) k (completeOddPrimes h top) * Real.sqrt N *
        (max (3127/500:ℝ) ((43/80:ℝ)*(h*k)) + (Real.log (N:ℝ)/1000000)) := by
  apply (complete_lowerFee_le_reserved hN hlo h hh top k hlevel).trans
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_right (complete_absoluteCount_le_full N h top k)
      (Real.sqrt_nonneg (N:ℝ))
  · have hm : (0:ℝ) ≤ max (3127/500:ℝ) ((43/80:ℝ)*(h*k)) :=
      le_trans (by norm_num) (le_max_left _ _)
    have hl : (0:ℝ) ≤ Real.log (N:ℝ) := by linarith
    positivity

/-- Reserved-coefficient transport of Linear80FullTable.lean:ordinary_lower_full_table. -/
theorem ordinary_lower_full_table {N : ℕ} (hN : 0 < N) (he : Even N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (h : ℝ) (hh : 0 < h) (top k : ℕ)
    (hk : top ≤ k) (hlevel : h*k ≤ (3/5:ℝ)*Real.log (N:ℝ)) (y : ℝ) :
    1-normalizedGap (logCost h) fullDensity false k (completeOddPrimes h top) -
      (absoluteCount (logCost h) k (completeOddPrimes h top) * Real.sqrt N *
          (max (3127/500:ℝ) ((43/80:ℝ)*(h*k)) + (Real.log (N:ℝ)/1000000)) +
        middleDebit false N (Real.exp (h*top)) y + squareDebit false N (Real.exp (h*top)) +
        deletionLoss false N) / normalizingMass false N (Real.exp (h*top)) ≤
    ordinaryPrimeSum false N (Real.exp (h*top)) y /
      normalizingMass false N (Real.exp (h*top)) := by
  apply le_trans _ (ordinary_lower_reserved hN he hlo h hh top k hk hlevel y)
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (normalizingMass_pos false hN _).le
  have hm : (0:ℝ) ≤ max (3127/500:ℝ) ((43/80:ℝ)*(h*k)) :=
    le_trans (by norm_num) (le_max_left _ _)
  have hl : (0:ℝ) ≤ Real.log (N:ℝ) := by linarith
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (complete_absoluteCount_le_full N h top k)
      (Real.sqrt_nonneg (N:ℝ)))
    (show 0 ≤ max (3127/500:ℝ) ((43/80:ℝ)*(h*k)) + (Real.log (N:ℝ)/1000000) by positivity)
  linarith

/-- Reserved-coefficient transport of Linear80Upper.lean:sourceA_masked_le_paper. -/
theorem sourceA_masked_le_reserved {N d : ℕ} [NeZero d]
    (hN : 0 < N) (hlo : 42.83 ≤ Real.log (N:ℝ)) (hd : Odd d)
    (hlevel : Real.log (d:ℝ) ≤ (3/5:ℝ)*Real.log (N:ℝ)) :
    |sourceA false N d - ((N:ℝ)/2)*localDensity N d| ≤
      Real.sqrt N * (max (3127/500:ℝ) ((43/80:ℝ)*Real.log d) + (Real.log (N:ℝ)/1000000)) := by
  by_cases hc : d.Coprime N
  · rw [localDensity_of_coprime hc, ← div_eq_mul_one_div]
    exact sourceA_le_reserved hN hlo hd hc.symm hlevel
  · rw [sourceA_zero_of_not_coprime false N d hc, localDensity_of_not_coprime hc]
    have hm : (0:ℝ) ≤ max (3127/500:ℝ) ((43/80:ℝ)*Real.log d) :=
      le_trans (by norm_num) (le_max_left _ _)
    have hl : (0:ℝ) ≤ Real.log (N:ℝ) := by linarith
    simp only [mul_zero, sub_zero, abs_zero]
    positivity

/-- Reserved-coefficient transport of Linear80Upper.lean:localResidual_le_paper. -/
theorem localResidual_le_reserved {N r : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (s : SieveData N r) (hr : Odd r)
    (h : ℝ) (hh : 0 ≤ h)
    (hbin : ∀ p ∈ s.primes, Real.log (p:ℝ) ≤ h*s.cost p)
    (hlevel : Real.log (r:ℝ)+h*s.capacity ≤ (3/5:ℝ)*Real.log (N:ℝ))
    (b : Bool) :
    |localResidual false N r s.cost b s.capacity s.primes ((N:ℝ)/2)| ≤
      rosserCount s.cost b s.capacity s.primes * Real.sqrt N *
        (max (3127/500:ℝ) ((43/80:ℝ)*(Real.log r+h*s.capacity)) + (Real.log (N:ℝ)/1000000)) := by
  have hrpos : 0 < r := hr.pos
  unfold localResidual rosserCount
  rw [Finset.sum_mul, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  by_cases hz : lambda s.cost b s.capacity s.primes d = 0
  · simp only [hz, Int.cast_zero, zero_mul, abs_zero, le_refl]
  · have hdpos := (divisorSet_spec s.nodup s.primeTable hd).1
    have hdodd : Odd d := by
      obtain ⟨ds, hs, rfl⟩ := mem_divisorSet.mp hd
      exact odd_prod_of_members (fun p hp => table_odd s p (hs.subset hp))
    have hmul := (coprime_divisor_of_table s.coprime hd).lcm_eq_mul
    have hpos : 0 < Nat.lcm r d := by rw [hmul]; exact Nat.mul_pos hrpos hdpos
    let : NeZero (Nat.lcm r d) := ⟨hpos.ne'⟩
    have hodd : Odd (Nat.lcm r d) := by rw [hmul]; exact hr.mul hdodd
    have hlogd := lambda_log_support s.nodup s.primeTable s.cost b s.capacity d h hh hbin hz
    have hl : Real.log (Nat.lcm r d:ℝ) ≤ Real.log (r:ℝ)+h*s.capacity := by
      rw [hmul, Nat.cast_mul, Real.log_mul (by exact_mod_cast hrpos.ne') (by exact_mod_cast hdpos.ne')]
      linarith
    have hb := sourceA_masked_le_reserved hN hlo hodd (hl.trans hlevel)
    have hmax : max (3127/500:ℝ) ((43/80:ℝ)*Real.log (Nat.lcm r d:ℝ)) ≤
        max (3127/500:ℝ) ((43/80:ℝ)*(Real.log r+h*s.capacity)) :=
      max_le_max le_rfl (mul_le_mul_of_nonneg_left hl (by norm_num))
    have hu := hb.trans (mul_le_mul_of_nonneg_left
      (show max (3127/500:ℝ) ((43/80:ℝ)*Real.log (Nat.lcm r d:ℝ)) + (Real.log (N:ℝ)/1000000) ≤
        max (3127/500:ℝ) ((43/80:ℝ)*(Real.log r+h*s.capacity)) + (Real.log (N:ℝ)/1000000) by linarith only [hmax]) (Real.sqrt_nonneg _))
    rw [abs_mul]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hu
      (abs_nonneg (lambda s.cost b s.capacity s.primes d : ℝ))

/-- Reserved-coefficient transport of Linear80Upper.lean:siftedA_upper_paper. -/
theorem siftedA_upper_reserved {N r : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (s : SieveData N r) (hr : Odd r)
    (h : ℝ) (hh : 0 ≤ h)
    (hbin : ∀ p ∈ s.primes, Real.log (p:ℝ) ≤ h*s.cost p)
    (hlevel : Real.log (r:ℝ)+h*s.capacity ≤ (3/5:ℝ)*Real.log (N:ℝ)) :
    siftedA false N s.cutoff r ≤ ((N:ℝ)/2)*localDensity N r *
      localMass s.cost true s.capacity s.primes N +
      rosserCount s.cost true s.capacity s.primes * Real.sqrt N *
        (max (3127/500:ℝ) ((43/80:ℝ)*(Real.log r+h*s.capacity)) + (Real.log (N:ℝ)/1000000)) := by
  have hrb := (abs_le.mp (localResidual_le_reserved hN hlo s hr h hh hbin hlevel true)).2
  by_cases hc : r.Coprime N
  · have hs := s.upper_bound false ((N:ℝ)/2)
    unfold SieveData.value SieveData.main at hs
    rw [← localResidual_eq_APResidual false N r s.primeTable s.avoids_N s.coprime hc] at hs
    rw [localDensity_of_coprime hc, ← div_eq_mul_one_div]
    linarith
  · rw [siftedA_zero_of_not_coprime false N s.cutoff r hc,
      localDensity_of_not_coprime hc, mul_zero, zero_mul, zero_add]
    have hm : (0:ℝ) ≤ max (3127/500:ℝ) ((43/80:ℝ)*(Real.log r+h*s.capacity)) :=
      le_trans (by norm_num) (le_max_left _ _)
    have hl : (0:ℝ) ≤ Real.log (N:ℝ) := by linarith
    have hcnt := rosserCount_nonneg s.cost true s.capacity s.primes
    positivity

/-- Reserved-coefficient transport of Linear80Middle.lean:fullUpperError. -/
def fullUpperError (N : ℕ) (h : ℝ) (top k : ℕ) (t : ℝ) : ℝ :=
  rosserCount (logCost h) true k (completeOddPrimes h top) * Real.sqrt N *
    (max (3127/500:ℝ) ((43/80:ℝ)*(t+h*k)) + (Real.log (N:ℝ)/1000000))

/-- Reserved-coefficient transport of Linear80Middle.lean:fullUpperError_nonneg. -/
lemma fullUpperError_nonneg {N : ℕ} (hlo : 42.83 ≤ Real.log (N:ℝ))
    (h : ℝ) (top k : ℕ) (t : ℝ) : 0 ≤ fullUpperError N h top k t := by
  have hc := rosserCount_nonneg (logCost h) true k (completeOddPrimes h top)
  have hm : (0:ℝ) ≤ max (3127/500:ℝ) ((43/80:ℝ)*(t+h*k)) :=
    le_trans (by norm_num) (le_max_left _ _)
  have hl : 0 ≤ Real.log (N:ℝ) := by linarith
  unfold fullUpperError
  positivity

/-- Reserved-coefficient transport of Linear80Middle.lean:complete_sifted_upper. -/
theorem complete_sifted_upper {N r : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (hr : Odd r) (h : ℝ) (hh : 0 < h)
    (top k : ℕ) (hc : r.Coprime (completePrimes N h top).prod)
    (hlevel : Real.log (r:ℝ)+h*k ≤ (3/5:ℝ)*Real.log (N:ℝ)) :
    siftedA false N (Real.exp (h*top)) r ≤
      ((N:ℝ)/2)*localDensity N r * eulerProduct N (Real.exp (h*top)) *
        (1+normalizedGap (logCost h) fullDensity true k (completeOddPrimes h top)) +
      fullUpperError N h top k (Real.log r) := by
  let s : SieveData N r := {
    cutoff := Real.exp (h*top), primes := completePrimes N h top,
    nodup := completePrimes_nodup N h top, primeTable := complete_prime N h top,
    table_eq := completePrimes_toFinset N h top, cost := logCost h,
    ordered := complete_ordered N h hh top, capacity := k, coprime := hc }
  have hs := siftedA_upper_reserved hN hlo s hr h hh.le
    (fun p _ => log_le_cost h hh p) hlevel
  have hm := complete_principal_upper N h hh top k
  have hd : 0 ≤ localDensity N r := by unfold localDensity; split_ifs <;> positivity
  have hp := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)/2) hd)
  have hcnt := rosserCount_sublist (logCost h) true k (completeOddPrimes_nodup h top)
    (show PrimeTable (completeOddPrimes h top) from fun p hp => ((mem_completeOddPrimes h top p).mp hp).1)
    (show (completePrimes N h top).Sublist (completeOddPrimes h top) from List.filter_sublist)
  have hn : 0 ≤ max (3127/500:ℝ) ((43/80:ℝ)*(Real.log r+h*k)) + (Real.log (N:ℝ)/1000000) := by
    have hm : (3127/500:ℝ) ≤ max (3127/500:ℝ) ((43/80:ℝ)*(Real.log r+h*k)) := le_max_left _ _
    linarith
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcnt (Real.sqrt_nonneg (N:ℝ))) hn
  exact hs.trans (by dsimp [s] at *; unfold fullUpperError; nlinarith only [hp,he])

/-- Reserved-coefficient transport of Linear80Middle.lean:normalizedUpperError. -/
def normalizedUpperError (N : ℕ) (h : ℝ) (top k : ℕ) (t : ℝ) : ℝ :=
  fullUpperError N h top k t /
    (((N:ℝ)/2)*eulerVolume fullDensity (completeOddPrimes h top))

/-- Reserved-coefficient transport of Linear80Middle.lean:prime_normalized_upper. -/
theorem prime_normalized_upper {N q : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (hq : q.Prime) (hq3 : 3 ≤ q)
    (h : ℝ) (hh : 0 < h) (top k : ℕ)
    (habove : Real.exp (h*top) < (q:ℝ))
    (hlevel : Real.log (q:ℝ)+h*k ≤ (3/5:ℝ)*Real.log (N:ℝ)) :
    siftedA false N (Real.exp (h*top)) q / normalizingMass false N (Real.exp (h*top)) ≤
      (1+normalizedGap (logCost h) fullDensity true k (completeOddPrimes h top)) / ((q:ℝ)-1) +
      normalizedUpperError N h top k (Real.log q) := by
  have hs := complete_sifted_upper hN hlo (hq.odd_of_ne_two (by omega)) h hh top k
    (prime_coprime_complete hq N h top habove) hlevel
  have hq3real : (3:ℝ) ≤ q := by exact_mod_cast hq3
  have hd : localDensity N q ≤ 1/((q:ℝ)-1) := by
    unfold localDensity
    split_ifs
    · rw [Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one]
    · exact one_div_nonneg.mpr (by linarith)
  have hg := full_upper_gap_nonneg h hh top k
  have hv := eulerProduct_pos N (Real.exp (h*top))
  have hnorm := normalizingMass_pos false hN (Real.exp (h*top))
  have hnormeq : normalizingMass false N (Real.exp (h*top)) =
      ((N:ℝ)/2)*eulerProduct N (Real.exp (h*top)) := by simp [normalizingMass]
  have hscale : (0:ℝ) < (N:ℝ)/2 := by positivity
  have hp := mul_le_mul_of_nonneg_left hd
    (mul_nonneg (mul_nonneg hscale.le hv.le) (by linarith : 0 ≤ 1+normalizedGap (logCost h) fullDensity true k (completeOddPrimes h top)))
  have hraw : siftedA false N (Real.exp (h*top)) q ≤
      normalizingMass false N (Real.exp (h*top)) *
        ((1+normalizedGap (logCost h) fullDensity true k (completeOddPrimes h top))/((q:ℝ)-1)) +
        fullUpperError N h top k (Real.log q) := by
    rw [hnormeq]
    simp only [div_eq_mul_inv] at hs hp ⊢
    nlinarith only [hs,hp]
  have he := div_le_div_of_nonneg_left (fullUpperError_nonneg hlo h top k (Real.log q))
    (mul_pos hscale (full_euler_pos h top))
    (mul_le_mul_of_nonneg_left (full_euler_le_source N h top) hscale.le)
  rw [← hnormeq] at he
  have hnraw := div_le_div_of_nonneg_right hraw hnorm.le
  rw [add_div] at hnraw
  have hcanc : normalizingMass false N (Real.exp (h*top)) *
      ((1+normalizedGap (logCost h) fullDensity true k (completeOddPrimes h top))/((q:ℝ)-1)) /
      normalizingMass false N (Real.exp (h*top)) =
      (1+normalizedGap (logCost h) fullDensity true k (completeOddPrimes h top))/((q:ℝ)-1) := by
    field_simp
  rw [hcanc] at hnraw
  exact hnraw.trans (add_le_add le_rfl he)

/-- Reserved-coefficient transport of Linear80MiddleBins.lean:normalizedUpperError_nonneg. -/
lemma normalizedUpperError_nonneg {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (h : ℝ) (top k : ℕ) (t : ℝ) :
    0 ≤ normalizedUpperError N h top k t :=
  div_nonneg (fullUpperError_nonneg hlo h top k t)
    (mul_nonneg (by positivity) (full_euler_pos h top).le)

/-- Reserved-coefficient transport of Linear80MiddleBins.lean:normalizedUpperError_mono. -/
lemma normalizedUpperError_mono {N : ℕ} (hN : 0 < N)
    (h : ℝ) (top k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    normalizedUpperError N h top k s ≤ normalizedUpperError N h top k t := by
  unfold normalizedUpperError fullUpperError
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (full_euler_pos h top).le)
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (rosserCount_nonneg _ _ _ _) (Real.sqrt_nonneg (N:ℝ)))
  have hs : (43/80:ℝ)*(s+h*k) ≤ (43/80:ℝ)*(t+h*k) :=
    mul_le_mul_of_nonneg_left (by linarith only [hst]) (by norm_num)
  exact add_le_add (max_le_max le_rfl hs) le_rfl

/-- Reserved-coefficient transport of Linear80MiddleBins.lean:binUpper. -/
def binUpper (N : ℕ) (h : ℝ) (top k : ℕ) (a b : ℝ) : ℝ :=
  ((1+normalizedGap (logCost h) fullDensity true k (completeOddPrimes h top)) *
      reciprocalInflation a * sourceHarmonics a b +
    highPrimeCount a b * normalizedUpperError N h top k b) / 2

/-- Reserved-coefficient transport of Linear80MiddleBins.lean:finite_half_bin_upper. -/
theorem finite_half_bin_upper {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (h : ℝ) (hh : 0 < h) (top k : ℕ)
    {D : Finset ℕ} {a b : ℝ} (ha : 200 < a) (hab : a ≤ b) (hw : b ≤ a+2)
    (hz : h*top ≤ a) (hlevel : b+h*k ≤ (3/5:ℝ)*Real.log (N:ℝ))
    (hD : ∀ q ∈ D, q.Prime ∧ a < Real.log (q:ℝ) ∧ Real.log (q:ℝ) ≤ b) :
    ((∑ q ∈ D, siftedA false N (Real.exp (h*top)) q) / 2) /
        normalizingMass false N (Real.exp (h*top)) ≤ binUpper N h top k a b := by
  let A := 1+normalizedGap (logCost h) fullDensity true k (completeOddPrimes h top)
  let E := normalizedUpperError N h top k b
  have hA : 0 ≤ A := by dsimp [A]; linarith [full_upper_gap_nonneg h hh top k]
  have hE : 0 ≤ E := normalizedUpperError_nonneg hN hlo h top k b
  have hI := reciprocalInflation_nonneg (show 0 < a by linarith)
  have hs : (∑ q ∈ D, siftedA false N (Real.exp (h*top)) q /
      normalizingMass false N (Real.exp (h*top))) ≤
      ∑ q ∈ D, (A*reciprocalInflation a*(q:ℝ)⁻¹+E) := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hp,hl,hu⟩ := hD q hq
    have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
    have hqa : Real.exp a < (q:ℝ) := (Real.exp_lt_exp.mpr hl).trans_eq (Real.exp_log hq0)
    have hq3 : 3 ≤ q := by
      have hhq : (2:ℝ) < q := by linarith [Real.add_one_le_exp a]
      have : 2 < q := by exact_mod_cast hhq
      omega
    have hpbound := prime_normalized_upper hN hlo hp hq3 h hh top k
      ((Real.exp_le_exp.mpr hz).trans_lt hqa) (by linarith)
    have hi := mul_le_mul_of_nonneg_left
      (reciprocal_predecessor_le (show 0 < a by linarith) hqa) hA
    have he := normalizedUpperError_mono hN h top k hu
    apply hpbound.trans
    dsimp [A,E] at hi ⊢
    simpa only [div_eq_mul_inv,mul_assoc,one_mul] using add_le_add hi he
  have hm := finite_prime_reciprocal ha hab hw hD
  have hc := finite_prime_count ha.le hab hD
  have hr := mul_le_mul_of_nonneg_left hm (mul_nonneg hA hI)
  have he := mul_le_mul_of_nonneg_right hc hE
  have htotal : (∑ q ∈ D, siftedA false N (Real.exp (h*top)) q /
      normalizingMass false N (Real.exp (h*top))) ≤
      A*reciprocalInflation a*sourceHarmonics a b + highPrimeCount a b*E := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const, nsmul_eq_mul] at hs
    exact hs.trans (add_le_add hr he)
  have hhalf := div_le_div_of_nonneg_right htotal (by norm_num : (0:ℝ) ≤ 2)
  rw [← Finset.sum_div] at hhalf
  simpa only [binUpper,A,E,div_right_comm] using hhalf

/-- Reserved-coefficient transport of Linear80MiddleBins.lean:binDebit_upper. -/
theorem binDebit_upper {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (h : ℝ) (hh : 0 < h) (top k : ℕ)
    {a b : ℝ} (ha : 200 < a) (hab : a ≤ b) (hw : b ≤ a+2)
    (hz : h*top ≤ a) (hlevel : b+h*k ≤ (3/5:ℝ)*Real.log (N:ℝ)) :
    binDebit N (Real.exp (h*top)) a b / normalizingMass false N (Real.exp (h*top)) ≤
      binUpper N h top k a b := by
  apply finite_half_bin_upper hN hlo h hh top k ha hab hw hz hlevel
  intro q hq
  simp only [ChenSections.LowerCounting.sievePrimes, Finset.mem_filter] at hq
  obtain ⟨_,hp,_,hl,hu⟩ := hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
  exact ⟨hp,(Real.lt_log_iff_exp_lt hq0).mpr hl,(Real.log_le_iff_le_exp hq0).mpr hu⟩

/-- Reserved-coefficient transport of Linear80MiddleBins.lean:middleDebit_grid_upper. -/
theorem middleDebit_grid_upper {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (h : ℝ) (hh : 0 < h) (hh2 : h ≤ 2)
    (top m : ℕ) (K : ℕ → ℕ) (hz : 200 < h*top)
    (hlevel : ∀ i ∈ Finset.range m, h*(top+i+1)+h*(K i) ≤ (3/5:ℝ)*Real.log (N:ℝ)) :
    middleDebit false N (Real.exp (h*top)) (Real.exp (h*(top+m))) /
        normalizingMass false N (Real.exp (h*top)) ≤
      ∑ i ∈ Finset.range m, binUpper N h top (K i) (h*(top+i)) (h*(top+i+1)) := by
  rw [middleDebit_grid N h hh.le top m,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hbase : h*top ≤ h*(top+i) := by nlinarith
  apply binDebit_upper hN hlo h hh top (K i) (hz.trans_le hbase)
    (by nlinarith) (by nlinarith) hbase (hlevel i hi)

/-- Reserved-coefficient transport of Linear80CellEnvelope.lean:cellError. -/
def cellError (state : Bool) (lo hi h : ℝ) (top k : ℕ) (t : ℝ) : ℝ :=
  (2 * rosserCount (logCost h) state k (completeOddPrimes h top) /
    eulerVolume fullDensity (completeOddPrimes h top)) * Real.exp (-lo/2) *
    (max (3127/500:ℝ) ((43/80:ℝ)*(t+h*k)) + (hi/1000000))

/-- Reserved-coefficient transport of Linear80CellEnvelope.lean:cellError_nonneg. -/
lemma cellError_nonneg (state : Bool) {lo hi : ℝ} (hhi : 0 ≤ hi)
    (h : ℝ) (top k : ℕ) (t : ℝ) : 0 ≤ cellError state lo hi h top k t := by
  have hc := rosserCount_nonneg (logCost h) state k (completeOddPrimes h top)
  have hE := full_euler_pos h top
  have hm : 0 ≤ max (3127/500:ℝ) ((43/80:ℝ)*(t+h*k)) :=
    (by norm_num : (0:ℝ) ≤ 3127/500).trans (le_max_left _ _)
  unfold cellError
  positivity

/-- Reserved-coefficient transport of Linear80CellEnvelope.lean:normalized_fee_le_cell. -/
theorem normalized_fee_le_cell (state : Bool) {N : ℕ} (hN : 0 < N)
    {lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ hi) (h : ℝ) (top k : ℕ) (t : ℝ) :
    (rosserCount (logCost h) state k (completeOddPrimes h top) * Real.sqrt N *
      (max (3127/500:ℝ) ((43/80:ℝ)*(t+h*k)) + (Real.log (N:ℝ)/1000000))) /
      normalizingMass false N (Real.exp (h*top)) ≤ cellError state lo hi h top k t := by
  let C := rosserCount (logCost h) state k (completeOddPrimes h top)
  let E := eulerVolume fullDensity (completeOddPrimes h top)
  let T := max (3127/500:ℝ) ((43/80:ℝ)*(t+h*k))
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hc : 0 ≤ C := rosserCount_nonneg _ _ _ _
  have he : 0 < E := full_euler_pos h top
  have ht : 0 ≤ T := (by norm_num : (0:ℝ) ≤ 3127/500).trans (le_max_left _ _)
  have hl : 0 ≤ Real.log (N:ℝ) := hlo0.trans hlo
  have hraw : 0 ≤ C * Real.sqrt N * (T + (Real.log (N:ℝ)/1000000)) := by positivity
  have hd : ((N:ℝ)/2)*E ≤ normalizingMass false N (Real.exp (h*top)) := by
    change ((N:ℝ)/2)*E ≤ ((N:ℝ)/2)*eulerProduct N (Real.exp (h*top))
    exact mul_le_mul_of_nonneg_left (full_euler_le_source N h top) (by positivity)
  have hdiv := div_le_div_of_nonneg_left hraw (mul_pos (by positivity) he) hd
  have hexp : Real.exp (-Real.log (N:ℝ)/2) ≤ Real.exp (-lo/2) :=
    Real.exp_le_exp.mpr (by linarith only [hlo])
  have ht' : T + (Real.log (N:ℝ)/1000000) ≤ T+(hi/1000000) := by linarith only [hhi]
  have hprod := mul_le_mul hexp ht' (by positivity : 0 ≤ T+(Real.log (N:ℝ)/1000000))
    (Real.exp_pos _).le
  have hbound := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*C/E by positivity)
  rw [sqrt_normalization hn C E (T+(Real.log (N:ℝ)/1000000)) he] at hdiv
  exact hdiv.trans (by simpa only [cellError,C,E,T,mul_assoc] using hbound)

/-- Reserved-coefficient transport of Linear80CellEnvelope.lean:normalizedUpperError_le_cell. -/
theorem normalizedUpperError_le_cell {N : ℕ} (hN : 0 < N)
    {lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ hi) (h : ℝ) (top k : ℕ) (t : ℝ) :
    normalizedUpperError N h top k t ≤ cellError true lo hi h top k t := by
  let C := rosserCount (logCost h) true k (completeOddPrimes h top)
  let E := eulerVolume fullDensity (completeOddPrimes h top)
  let T := max (3127/500:ℝ) ((43/80:ℝ)*(t+h*k))
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hc : 0 ≤ C := rosserCount_nonneg _ _ _ _
  have he : 0 < E := full_euler_pos h top
  have ht : 0 ≤ T := (by norm_num : (0:ℝ) ≤ 3127/500).trans (le_max_left _ _)
  have hl : 0 ≤ Real.log (N:ℝ) := hlo0.trans hlo
  have hexp : Real.exp (-Real.log (N:ℝ)/2) ≤ Real.exp (-lo/2) :=
    Real.exp_le_exp.mpr (by linarith only [hlo])
  have ht' : T + (Real.log (N:ℝ)/1000000) ≤ T+(hi/1000000) := by linarith only [hhi]
  have hprod := mul_le_mul hexp ht' (by positivity : 0 ≤ T+(Real.log (N:ℝ)/1000000))
    (Real.exp_pos _).le
  have hbound := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*C/E by positivity)
  change C*Real.sqrt (N:ℝ)*(T+(Real.log (N:ℝ)/1000000))/(((N:ℝ)/2)*E) ≤ _
  rw [sqrt_normalization hn C E (T+(Real.log (N:ℝ)/1000000)) he]
  simpa only [cellError,C,E,T,mul_assoc] using hbound

/-- Reserved-coefficient transport of Linear80CellEnvelope.lean:cellBinUpper. -/
def cellBinUpper (lo hi h : ℝ) (top k : ℕ) (a b : ℝ) : ℝ :=
  ((1+normalizedGap (logCost h) fullDensity true k (completeOddPrimes h top)) *
      reciprocalInflation a * sourceHarmonics a b +
    highPrimeCount a b * cellError true lo hi h top k b) / 2

/-- Reserved-coefficient transport of Linear80CellEnvelope.lean:binUpper_le_cell. -/
lemma binUpper_le_cell {N : ℕ} (hN : 0 < N)
    {lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ hi) (h : ℝ) (top k : ℕ)
    {a b : ℝ} (ha : 200 ≤ a) (hab : a ≤ b) :
    binUpper N h top k a b ≤ cellBinUpper lo hi h top k a b := by
  have hc : 0 ≤ highPrimeCount a b := by
    simpa using finite_prime_count (D:=∅) ha hab (by simp)
  have he := mul_le_mul_of_nonneg_left
    (normalizedUpperError_le_cell hN hlo0 hlo hhi h top k b) hc
  unfold binUpper cellBinUpper
  linarith only [he]

/-- Reserved-coefficient transport of Linear80CellEnvelope.lean:middleDebit_cell_upper. -/
theorem middleDebit_cell_upper {N : ℕ} (hN : 0 < N)
    {lo hi : ℝ} (hlo0 : 42.83 ≤ lo) (hlo : lo ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ hi) (h : ℝ) (hh : 0 < h) (hh2 : h ≤ 2)
    (top m : ℕ) (K : ℕ → ℕ) (hz : 200 < h*top)
    (hlevel : ∀ i ∈ Finset.range m, h*(top+i+1)+h*(K i) ≤ (3/5:ℝ)*lo) :
    middleDebit false N (Real.exp (h*top)) (Real.exp (h*(top+m))) /
        normalizingMass false N (Real.exp (h*top)) ≤
      ∑ i ∈ Finset.range m, cellBinUpper lo hi h top (K i) (h*(top+i)) (h*(top+i+1)) := by
  apply (middleDebit_grid_upper hN (hlo0.trans hlo) h hh hh2 top m K hz
    (fun i hi' => (hlevel i hi').trans (by nlinarith only [hlo]))).trans
  apply Finset.sum_le_sum
  intro i _
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  apply binUpper_le_cell hN (by linarith only [hlo0]) hlo hhi h top (K i)
  · nlinarith
  · nlinarith

/-- Reserved-coefficient transport of Linear80CellEnvelope.lean:cellLower. -/
def cellLower (lo hi h : ℝ) (top k m : ℕ) (K : ℕ → ℕ) : ℝ :=
  1-normalizedGap (logCost h) fullDensity false k (completeOddPrimes h top) -
    cellError false lo hi h top k 0 -
    (∑ i ∈ Finset.range m, cellBinUpper lo hi h top (K i) (h*(top+i)) (h*(top+i+1))) -
    1/(10:ℝ)^24

/-- Reserved-coefficient transport of Linear80CellEnvelope.lean:ordinary_lower_cell. -/
theorem ordinary_lower_cell {N : ℕ} (hN : 0 < N) (he : Even N)
    {lo hi : ℝ} (hlo0 : 42.83 ≤ lo) (hlo : lo ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ hi) (hhi5 : hi ≤ 5000)
    (h : ℝ) (hh : 0 < h) (hh2 : h ≤ 2) (top k m : ℕ) (K : ℕ → ℕ)
    (hk : top ≤ k) (hz : 200 < h*top) (hzlevel : 2*(h*top) ≤ lo)
    (hmain : h*k ≤ (3/5:ℝ)*lo)
    (hlevel : ∀ i ∈ Finset.range m, h*(top+i+1)+h*(K i) ≤ (3/5:ℝ)*lo) :
    cellLower lo hi h top k m K ≤
      ordinaryPrimeSum false N (Real.exp (h*top)) (Real.exp (h*(top+m))) /
        normalizingMass false N (Real.exp (h*top)) := by
  have hf := normalized_fee_le_cell false hN (by linarith only [hlo0]) hlo hhi h top k 0
  simp only [zero_add] at hf
  have hm := middleDebit_cell_upper hN hlo0 hlo hhi h hh hh2 top m K hz hlevel
  have hc := linear_corrections_exp_cutoff hN he h top hz.le
    (hzlevel.trans hlo) (hhi.trans hhi5)
  have hr := ordinary_lower_full_table hN he (hlo0.trans hlo) h hh top k hk
    (hmain.trans (by nlinarith only [hlo])) (Real.exp (h*(top+m)))
  have hid : absoluteCount (logCost h) k (completeOddPrimes h top) =
      rosserCount (logCost h) false k (completeOddPrimes h top) := rfl
  rw [hid] at hr
  simp only [add_div] at hr hc
  unfold cellLower
  linarith only [hf,hm,hc,hr]

end
end Section4Integration.HighRange10.Tight

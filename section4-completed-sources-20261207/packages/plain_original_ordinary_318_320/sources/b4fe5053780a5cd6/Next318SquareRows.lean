import Section4Integration.FirstCellMediumSquareClosed
import Section4Integration.FirstCellPrimePowerClosed

/-! New logN<=(1971/32) pruning/square-row consumer. Frozen full primitive
and finite row certificates are imported unchanged. Bounds use123 prime
factors,138 pruning roots,2125 pruning cost and2141 mixed-column cost. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace Section4.Next318SquareRows
open ChenSections LowerArithmetic LowerOrdinaryProof LowerRowProof Manuscript
open SquarefreeCharacters PrimitiveCharacters
open scoped BigOperators Classical
noncomputable section

theorem number_of_pruning_roots_1971 {N : ℕ} (hN : N ≠ 0) (hlog : Real.log (N : ℝ) ≤ (1971/32)) :
    (pruningRoots N).card ≤ 138 := by
  have hsmall : (LowerOrdinary.firstCellSievePrimes N).card ≤ 15 := by
    unfold LowerOrdinary.firstCellSievePrimes
    refine (Finset.card_le_card (Finset.filter_subset ..)).trans ?_
    rw [LowerOrdinary.small_odd_prime_list]
    decide
  have hNfac := card_primeFactors_log_two N hN
  have h' := mul_le_mul_of_nonneg_left (show (0.5 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg N.primeFactors.card)
  have hlt : (N.primeFactors.card : ℝ) < 124 := by linarith
  have hnat : N.primeFactors.card < 124 := by exact_mod_cast hlt
  have : N.primeFactors.card ≤ 123 := by omega
  have h := Finset.card_union_le N.primeFactors (LowerOrdinary.firstCellSievePrimes N)
  unfold pruningRoots
  omega

theorem character_pruning_cost_1971 {N f : ℕ} [NeZero f] (hN : 0 < N)
    (hlog : Real.log (N : ℝ) ≤ (1971/32)) (χ : DirichletCharacter ℂ f) :
    ‖fullColumn N f χ - ∑ n ∈ prunedInputs N, (mangoldtWeight N n : ℂ) * χ (n : ZMod f)‖ ≤ 2125 := by
  classical
  let column (n : ℕ) := (mangoldtWeight N n : ℂ) * χ (n : ZMod f)
  let discarded := (Finset.range N).filter (fun n => ¬∀ p ∈ pruningRoots N, ¬p ∣ n)
  have hdiscard (n : ℕ) (hn : n ∈ discarded) : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  have hweight (n : ℕ) (hn : n ∈ discarded) : ‖column n‖ ≤ mangoldtWeight N n := by
    dsimp [column]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mangoldtWeight_nonneg (hdiscard n hn))]
    exact mul_le_of_le_one_right (mangoldtWeight_nonneg (hdiscard n hn)) (χ.norm_le_one _)
  have hr := restore_small_prime_chains hN discarded (pruningRoots N) (fun n => ‖column n‖) hdiscard
    (fun p hp => by rcases Finset.mem_union.mp hp with hp|hp
                    exact Nat.prime_of_mem_primeFactors hp
                    exact (LowerOrdinary.mem_firstCellSievePrimes.mp hp).1) hweight
  have he : discarded.filter (fun n => ∀ p ∈ pruningRoots N, ¬p ∣ n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hd,hclean⟩ := Finset.mem_filter.mp hn
    exact (Finset.mem_filter.mp hd).2 hclean
  rw [he,Finset.sum_empty,zero_add] at hr
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range N)
    (fun n => ∀ p ∈ pruningRoots N, ¬p ∣ n) column
  rw [← prunedInputs_eq N hN.ne'] at hpart
  change (∑ n ∈ prunedInputs N, column n) + (∑ n ∈ discarded, column n) = fullColumn N f χ at hpart
  change ‖fullColumn N f χ - ∑ n ∈ prunedInputs N, column n‖ ≤ _
  rw [← hpart,add_sub_cancel_left]
  have hcard : ((pruningRoots N).card : ℝ) ≤ 138 := by exact_mod_cast number_of_pruning_roots_1971 hN.ne' hlog
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc
    _ ≤ ∑ n ∈ discarded, ‖column n‖ := norm_sum_le _ _
    _ ≤ _ := hr
    _ ≤ 138*((1971/32)/4 : ℝ) := mul_le_mul hcard (by linarith) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

theorem primitive_mixed_column_comparison_1971 {N M q j : ℕ} [NeZero M] (hN : 0 < N)
    (hhi : Real.log (N : ℝ) ≤ (1971/32)) (hq : q.Prime) (hj : 0 < j)
    (hinputs : ∀ n ∈ outerInputs N (q^j), n.Coprime M) (χ : DirichletCharacter ℂ M) :
    ‖(∑ n ∈ outerInputs N (q^j), (mangoldtWeight N n : ℂ)*χ (n : ZMod M)) -
      fullColumn N χ.conductor χ.primitiveCharacter‖ ≤ 2141 := by
  let : NeZero χ.conductor := ⟨fun h => by
    have hd := χ.conductor_dvd_level
    rw [h,zero_dvd_iff] at hd
    exact NeZero.ne M hd⟩
  have heq := Finset.sum_congr (s₁ := outerInputs N (q^j)) rfl (fun n hn =>
    congrArg (fun z : ℂ => (mangoldtWeight N n : ℂ)*z) (primitive_value_on_coprime χ (hinputs n hn)))
  rw [heq]
  let middle := ∑ n ∈ prunedInputs N, (mangoldtWeight N n : ℂ)*χ.primitiveCharacter (n : ZMod χ.conductor)
  have h1 := additional_outer_pruning hN hq hj χ.primitiveCharacter
  have h2 := character_pruning_cost_1971 hN hhi χ.primitiveCharacter
  rw [norm_sub_rev] at h1 h2
  have h := dist_triangle (∑ n ∈ outerInputs N (q^j), (mangoldtWeight N n : ℂ)*χ.primitiveCharacter
    (n : ZMod χ.conductor)) middle (fullColumn N χ.conductor χ.primitiveCharacter)
  simp only [dist_eq_norm] at h
  exact h.trans ((add_le_add h1 h2).trans (by linarith))

theorem centered_mixed_column_1971 {N M q j : ℕ} [NeZero M] (hN : 0 < N)
    (hhi : Real.log (N : ℝ) ≤ (1971/32)) (hq : q.Prime) (hj : 0 < j) (hNM : N.Coprime M)
    (hinputs : ∀ n ∈ outerInputs N (q^j), n.Coprime M) (χ : DirichletCharacter ℂ M) :
    ‖weightedOuterColumn N (q^j) M χ - (if χ = 1 then (N : ℂ)/6 else 0)‖ ≤
      ‖fullColumn N χ.conductor χ.primitiveCharacter - (if χ = 1 then (N : ℂ)/6 else 0)‖ + 2141 := by
  let main : ℂ := if χ=1 then (N : ℂ)/6 else 0
  let terms := ∑ n ∈ outerInputs N (q^j), (mangoldtWeight N n : ℂ)*χ (n : ZMod M)
  have hphase : star (χ ((N : ℤ) : ZMod M)) * main = main := by
    by_cases hone : χ=1
    · subst χ
      rw [← ZMod.coe_unitOfIsCoprime (N : ℤ) hNM.isCoprime, MulChar.one_apply_coe,star_one,one_mul]
    · simp [main,hone]
  change ‖star (χ ((N : ℤ) : ZMod M))*terms-main‖ ≤ _
  rw [← hphase,← mul_sub,norm_mul,norm_star]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  have h := dist_triangle terms (fullColumn N χ.conductor χ.primitiveCharacter) main
  simp only [dist_eq_norm] at h
  apply h.trans
  rw [add_comm]
  exact add_le_add (le_refl _) (primitive_mixed_column_comparison_1971 hN hhi hq hj hinputs χ)

theorem averaged_primitive_transfer_1971 {N M q j : ℕ} [NeZero M] (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (1971/32))
    (hq : q.Prime) (hj : 0 < j) (hNM : N.Coprime M)
    (hinputs : ∀ n ∈ outerInputs N (q^j), n.Coprime M)
    (family : DirichletCharacter ℂ (q^j) → DirichletCharacter ℂ M) (B : ℝ)
    (hfull : (∑ ξ : DirichletCharacter ℂ (q^j),
      ‖fullColumn N (family ξ).conductor (family ξ).primitiveCharacter -
        (if family ξ = 1 then (N : ℂ)/6 else 0)‖) ≤ ((q^j).totient : ℝ)*(Real.sqrt N*B + 2)) :
    (∑ ξ : DirichletCharacter ℂ (q^j),
      ‖weightedOuterColumn N (q^j) M (family ξ) -
        (if family ξ = 1 then (N : ℂ)/6 else 0)‖) ≤
      ((q^j).totient : ℝ) * (Real.sqrt N*(B+0.00001)) := by
  let : NeZero (q^j) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (DirichletCharacter ℂ (q^j))))
    (fun ξ _ => centered_mixed_column_1971 hN hhi hq hj hNM hinputs (family ξ))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,nsmul_eq_mul] at hsum
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrec : 1/Real.sqrt (N : ℝ) < 0.000000000502 := by
    calc
      _ = Real.exp (-(Real.log N/2)) := by rw [Real.exp_neg,Real.exp_half,Real.exp_log hNr,one_div]
      _ ≤ Real.exp ((-42.83 : ℝ)/2) := Real.exp_le_exp.mpr (by linarith)
      _ < _ := LowerOrdinary.exp_negative_half_bound
  have hsmall := (div_lt_iff₀ (Real.sqrt_pos.mpr hNr)).mp hrec
  apply hsum.trans
  apply (add_le_add hfull le_rfl).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem upper_from_full_quadratic_1971 {N q j : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (1971/32))
    (hq : q.Prime) (hj : 0 < j) (hNv : N.Coprime (q^j))
    (H T : Finset ℕ) (hH : H ⊆ LowerOrdinary.firstCellSievePrimes N)
    (hT : T ⊆ LowerOrdinary.firstCellSievePrimes N) (hd : Disjoint H T)
    (hv : (q^j).Coprime (∏ p ∈ H ∪ T, p))
    (hfull : fullOuterCharacterEstimate N q j H T) :
    siftedProgression N (q^j) ≤
      (quadraticUpper T primeDensity * (((N : ℂ)/6)/((q^j).totient : ℂ)*∏ p ∈ H, (1-primeDensity p))).re +
        upperAbsolute T (fun E =>
          ((∏ p ∈ H, (1-1/((p : ℝ)-1))) * ∏ p ∈ E, (1-1/((p : ℝ)-1))) *
            Real.sqrt N * (2 : ℝ)^H.card * (outerZeroBase q j+0.00001 +
              (50/193)*(Real.log ((∏ p ∈ E, p : ℕ) : ℝ)+(∑ p ∈ H, Real.log (p : ℝ))/2))) +
        15*(Real.log N/4) := by
  let : NeZero (q^j) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hp (p : ℕ) (h : p ∈ H ∪ T) : Nat.Prime p ∧ 2 < p := by
    obtain ⟨hprime,h₃,_⟩ := LowerOrdinary.mem_firstCellSievePrimes.mp (Finset.union_subset hH hT h)
    exact ⟨hprime,h₃⟩
  apply (progression_mixed_bound hN hNv H T hH hT hd hv).trans
  refine add_le_add (add_le_add le_rfl (upper_absolute_mono T _ _ ?_)) le_rfl
  intro E hE
  have h₁ : H ∪ E ⊆ H ∪ T := Finset.union_subset_union_right hE
  apply centered_head_log_bound N H E (hd.mono_right hE) (fun p h => hp p (h₁ h))
    (Nat.coprime_prod_right_iff.mpr (fun p h => Nat.coprime_prod_right_iff.mp hv p (h₁ h)))
    (outerZeroBase q j+0.00001)
  intro S hS χ hχ
  have hs := Finset.mem_powerset.mp hS
  have hse : S ∪ E ⊆ H ∪ T := Finset.union_subset_union hs hE
  have hpr (p : ℕ) (h : p ∈ S ∪ E) := (hp p (hse h)).1
  have hsmall : S ∪ E ⊆ LowerOrdinary.firstCellSievePrimes N := hse.trans (Finset.union_subset hH hT)
  let u := ∏ p ∈ S ∪ E, p
  let : NeZero ((q^j)*u) := ⟨mul_ne_zero (pow_ne_zero _ hq.ne_zero) (squarefree_prime_product _ hpr).ne_zero⟩
  have hNm : N.Coprime ((q^j)*u) := Nat.coprime_mul_iff_right.mpr ⟨hNv,Nat.coprime_prod_right_iff.mpr
    (fun p h => ((hpr p h).coprime_iff_not_dvd.mpr (LowerOrdinary.mem_firstCellSievePrimes.mp (hsmall h)).2.2.2).symm)⟩
  have hin (n : ℕ) (hn : n ∈ outerInputs N (q^j)) : n.Coprime ((q^j)*u) := by
    obtain ⟨hpruned,hnv⟩ := Finset.mem_filter.mp hn
    exact Nat.coprime_mul_iff_right.mpr ⟨hnv,Nat.coprime_prod_right_iff.mpr
      (fun p h => ((hpr p h).coprime_iff_not_dvd.mpr ((Finset.mem_filter.mp hpruned).2.2 p (hsmall h))).symm)⟩
  have h := averaged_primitive_transfer_1971 hN hlo hhi hq hj hNm hin (fun ξ => glue (q^j) u (ξ,χ))
    (outerZeroBase q j+(50/193)*Real.log u) (hfull E hE S hS χ hχ)
  apply h.trans_eq
  ring

theorem actual_upper_amplitude_1971 {N q j : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (1971/32))
    (hq : q.Prime) (hj : 0 < j) (hNv : N.Coprime (q^j))
    (H T : Finset ℕ) (hH : H ⊆ LowerOrdinary.firstCellSievePrimes N)
    (hT : T ⊆ LowerOrdinary.firstCellSievePrimes N) (hd : Disjoint H T)
    (hv : (q^j).Coprime (∏ p ∈ H ∪ T, p)) (hfull : fullOuterCharacterEstimate N q j H T) :
    siftedProgression N (q^j) ≤
      ((N : ℝ)/6)/(q^j).totient * survivalProduct H * secondOrderCoefficient T ∅ realDensity +
      survivalProduct H * Real.sqrt N * (2 : ℝ)^H.card * rowRemainder q j H T + 15*(Real.log N/4) := by
  have h := upper_from_full_quadratic_1971 hN hlo hhi hq hj hNv H T hH hT hd hv hfull
  apply h.trans_eq
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) rfl
  · have h₁ : ((survivalProduct H : ℝ) : ℂ) = ∏ p ∈ H, (1-primeDensity p) := by
      change (((∏ p ∈ H, (1-realDensity p)) : ℝ) : ℂ) = _
      push_cast
      simp only [density_to_complex]
    have heq : quadraticUpper T primeDensity * (((N : ℂ)/6)/((q^j).totient : ℂ) *
        ∏ p ∈ H, (1-primeDensity p)) =
        (((N : ℝ)/6/(q^j).totient * survivalProduct H * secondOrderCoefficient T ∅ realDensity : ℝ) : ℂ) := by
      rw [← quadratic_upper_to_real,← h₁]
      push_cast
      ring
    rw [heq,Complex.ofReal_re]
  · let scale := survivalProduct H * Real.sqrt N * (2 : ℝ)^H.card
    have hfun : (fun E : Finset ℕ => ((∏ p ∈ H, (1-1/((p : ℝ)-1))) *
        ∏ p ∈ E, (1-1/((p : ℝ)-1))) * Real.sqrt N * (2 : ℝ)^H.card *
          (outerZeroBase q j+0.00001 + (50/193)*(Real.log ((∏ p ∈ E, p : ℕ) : ℝ) +
            (∑ p ∈ H, Real.log (p : ℝ))/2))) =
        fun E => (∏ p ∈ E, (1-realDensity p))*(scale*rowConductorCost q j H E) := by
      funext E
      unfold scale survivalProduct realDensity rowConductorCost
      ring
    rw [hfun,upper_absolute_amplitude]
    unfold rowRemainder conductorAmplitude
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E _
    dsimp only [scale]
    ring

theorem normalized_full_row_1971 {N q j : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (1971/32))
    (hq : q.Prime) (hlarge : 59 ≤ q) (hj : 0 < j) (hNv : N.Coprime (q^j))
    (P H T : Finset ℕ) (hA : LowerOrdinary.firstCellSievePrimes N ⊆ P) (hH : H ⊆ P) (hT : T ⊆ P)
    (hd : Disjoint H T) (hp : ∀ p ∈ P, 2 < p) (hsum : (∑ p ∈ T, realDensity p) ≤ 1)
    (hv : (q^j).Coprime (∏ p ∈ (H ∩ LowerOrdinary.firstCellSievePrimes N) ∪
      (T ∩ LowerOrdinary.firstCellSievePrimes N), p))
    (hfull : fullOuterCharacterEstimate N q j (H ∩ LowerOrdinary.firstCellSievePrimes N)
      (T ∩ LowerOrdinary.firstCellSievePrimes N)) :
    siftedProgression N (q^j) ≤ ((N : ℝ)/6*lowerProduct N) *
      (survivalProduct H * secondOrderCoefficient T ∅ realDensity / survivalProduct P / (q^j).totient +
        (6*(2 : ℝ)^H.card * survivalProduct H / survivalProduct P * Real.exp (-42.83/2))*rowRemainder q j H T) +
      15*(Real.log N/4) := by
  let A := LowerOrdinary.firstCellSievePrimes N
  have hraw := actual_upper_amplitude_1971 hN hlo hhi hq hj hNv (H ∩ A) (T ∩ A) Finset.inter_subset_right
    Finset.inter_subset_right (hd.mono Finset.inter_subset_left Finset.inter_subset_left) hv hfull
  have hpr := principal_retained_bound P A H T hA hH hT hd hp hsum
  have hre := remainder_retained_bound hlarge hj P A H T hA hH hT hd hp
  have hpP := survival_pos P hp
  have hpA := survival_pos A (fun p h => hp p (hA h))
  have hpH := survival_pos H (fun p h => hp p (hH h))
  have hpφ : (0:ℝ) < (q^j).totient := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hq.pos j)
  have h₁ : survivalProduct (H ∩ A)*secondOrderCoefficient (T ∩ A) ∅ realDensity ≤
      survivalProduct A * survivalProduct H * secondOrderCoefficient T ∅ realDensity / survivalProduct P :=
    (le_div_iff₀ hpP).mpr (by linarith only [hpr])
  have h₂ : survivalProduct (H ∩ A) * ((2:ℝ)^(H ∩ A).card*rowRemainder q j (H ∩ A) (T ∩ A)) ≤
      survivalProduct A * survivalProduct H * ((2:ℝ)^H.card*rowRemainder q j H T) / survivalProduct P :=
    (le_div_iff₀ hpP).mpr (by linarith only [hre])
  have hR := row_remainder_nonnegative hlarge hj H T (fun p h => hp p (hH h)) (fun p h => hp p (hT h))
  have hmain := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ((N : ℝ)/6)/(q^j).totient by positivity)
  have herr := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg N)
  have hs := mul_le_mul_of_nonneg_right (sqrt_scaled_upper hN hlo)
    (show 0 ≤ survivalProduct A * survivalProduct H * ((2:ℝ)^H.card*rowRemainder q j H T) / survivalProduct P by positivity)
  have ha : lowerProduct N=survivalProduct A := lowerProduct_eq N
  rw [ha]
  simp only [div_eq_mul_inv] at hraw hmain herr hs ⊢
  ring_nf at hraw hmain herr hs ⊢
  linarith only [hraw,hmain,herr,hs]

theorem regular_row_bound_1971 {N q : ℕ} (hN : 0 < N) (hlo : 42.83 ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (1971/32)) (hq : q.Prime) (hlarge : 59 ≤ q)
    {r : Row} (hr : r ∈ firstRows++squareRows) (hregular : r.sampled=false)
    (hj : r.j=1 ∨ r.j=2) (hndiv : ¬q ∣ N)
    (hfull : fullOuterCharacterEstimate N q r.j (headBlock r ∩ LowerOrdinary.firstCellSievePrimes N)
      (tailSet r ∩ LowerOrdinary.firstCellSievePrimes N)) :
    siftedProgression N (q^r.j) ≤ ((N : ℝ)/6*lowerProduct N) *
      (weight r.j r.coeff (Real.log q)/q) + 15*(Real.log N/4) := by
  obtain ⟨-,hhead,htail,hh,ht,hd⟩ := block_data hr
  have hj' : 0 < r.j := by rcases hj with h|h <;> omega
  have hco : N.Coprime (q^r.j) := (Nat.coprime_pow_right_iff hj' _ _).mpr ((hq.coprime_iff_not_dvd.mpr hndiv).symm)
  have hA : LowerOrdinary.firstCellSievePrimes N ⊆ smallPrimes.toFinset := by
    rw [full_small_set]
    exact Finset.filter_subset ..
  have hsum : (∑ p ∈ tailSet r, realDensity p) ≤ 1 := by
    rw [tailSet,density_sum_list _ htail]
    exact_mod_cast (row_sieve_data hr).2.2.le
  have hu := normalized_full_row_1971 hN hlo hhi hq hlarge hj' hco smallPrimes.toFinset (headBlock r) (tailSet r)
    hA hh ht hd (fun p hp => (all_small_prime_data p hp).2.1) hsum (coprime_actual_row hq hlarge hj' N hr) hfull
  rw [weight_per_prime q hq r.j hj]
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left (coefficient_dominates_normalization q hr hregular)
    (mul_nonneg (by positivity) (lowerProduct_pos N).le)) le_rfl)


theorem sampled_square_row_1971 {N q : ℕ} (hN : 0 < N) (he : Even N)
    (hlog : Real.log (N : ℝ) ≤ (1971/32)) (hp : q.Prime) (hq : Odd q) :
    siftedProgression N (q*q) ≤ (((1971/32)/43)*(((N : ℝ)/6)*lowerProduct N))*
        (LowerRowProof.weight 2 LowerRowProof.oddMultiples (Real.log q)/q) + Real.log N/4 := by
  let v : ℝ := LowerRowProof.survival LowerRowProof.smallPrimes
  have hv : 0 < v := by
    norm_num [v,LowerRowProof.survival,LowerRowProof.smallPrimes,LowerRowProof.density]
  have hvs : v ≤ lowerProduct N := full_small_survival_le N
  have ha : LowerRowProof.oddMultiples.A = 43 / (2*v) := by
    simp [LowerRowProof.oddMultiples,v]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hphi : (0 : ℝ) < (q^2).totient := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 2)
  have hphile : ((q^2).totient : ℝ) ≤ (q : ℝ)^2 := by exact_mod_cast Nat.totient_le (q^2)
  have hfrac := div_le_div_of_nonneg_left (show 0 ≤ (N : ℝ)*(1971/32) by positivity)
    (show 0 < 12*((q^2).totient : ℝ) by positivity) (show 12*((q^2).totient : ℝ) ≤ 12*(q:ℝ)^2 by linarith)
  rw [LowerRowProof.weight_per_prime q hp 2 (Or.inr rfl)]
  change _ ≤ (((1971/32)/43)*(((N : ℝ)/6)*lowerProduct N))*(LowerRowProof.oddMultiples.A/(q^2).totient+0+0*_) + _
  rw [ha,zero_mul,add_zero,add_zero]
  calc
    _ ≤ Real.log N*((N : ℝ)/(12*(q*q : ℕ))+1/4) := siftedProgression_odd_multiples_bound hN he (hq.mul hq)
    _ = Real.log N * ((N : ℝ)/(12*(q:ℝ)^2)) + Real.log N/4 := by push_cast; ring
    _ ≤ (1971/32) * ((N : ℝ)/(12*(q:ℝ)^2)) + Real.log N/4 :=
      add_le_add (mul_le_mul_of_nonneg_right hlog (by positivity)) le_rfl
    _ ≤ (((N : ℝ)/6)*v)*((1971/32)/(2*v)/(q^2).totient) + Real.log N/4 := by
      refine add_le_add ?_ le_rfl
      calc
        _ = ((N : ℝ)*(1971/32))/(12*(q:ℝ)^2) := by ring
        _ ≤ ((N : ℝ)*(1971/32))/(12*((q^2).totient : ℝ)) := hfrac
        _ = _ := by field_simp; ring
    _ ≤ (((N : ℝ)/6)*lowerProduct N)*((1971/32)/(2*v)/(q^2).totient) + Real.log N/4 := add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvs (by positivity)) (by positivity)) le_rfl

    _ = _ := by ring

end
end Section4.Next318SquareRows

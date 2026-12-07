import Section4Integration.HighRange04CountData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
namespace Section4Integration.HighRange04.Count
open scoped BigOperators Classical
open Section4.RosserMultiBin Section4.RosserLogBins
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteInputs
open Section4Integration.LinearFiniteCells Section4Integration.LinearSharpCountInput
open Section4Integration.LinearProductionScaledCount
open Section4Integration.LinearProductionCountTable
noncomputable section

lemma smallLengths_actual (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 9) :
    (oddBin 1 436 j).length = (smallLengths.get j).toNat := by
  interval_cases j
  · rw [primes_1_actual 436 (by decide)]; decide +kernel
  · rw [primes_2_actual 436 (by decide)]; decide +kernel
  · rw [primes_3_actual 436 (by decide)]; decide +kernel
  · rw [primes_4_actual 436 (by decide)]; decide +kernel
  · rw [primes_5_actual 436 (by decide)]; decide +kernel
  · rw [primes_6_actual 436 (by decide)]; decide +kernel
  · rw [primes_7_actual 436 (by decide)]; decide +kernel
  · rw [primes_8_actual 436 (by decide)]; decide +kernel
  · rw [primes_9_actual 436 (by decide)]; decide +kernel

def countMajorant (j : ℕ) : ℚ :=
  if j ≤ 9 then (smallLengths.get j).toNat * countRatio^j
  else if j ≤ 200 then lowCountMajorant j else highCountMajorant j

lemma actual_scaled_card (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 436) :
    ((oddBin 1 436 j).length : ℝ) * (countRatio : ℝ)^j ≤ (countMajorant j : ℝ) := by
  unfold countMajorant
  split
  · rename_i hj9
    rw [smallLengths_actual j hj hj9]
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, le_refl]
  · rename_i hj9
    split
    · exact oddBin_scaled_card_le_low 436 j (by omega) hu
    · exact oddBin_scaled_card_le_high 436 j (by omega) hu

def inputCheck (j : ℕ) : Bool :=
  decide (countMajorant j ≤ (masses.get j).toNat / (countScale : ℚ)) &&
  momentCheck countScale (masses.get j).toNat (degree j) (coeffs.get j) &&
  rowNonnegative (degree j) (coeffs.get j)

theorem all_inputs_checked :
    (List.range 437).all (fun j => if 1 ≤ j then inputCheck j else true) = true := by
  decide +kernel

lemma input_checked (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 436) : inputCheck j = true := by
  have h := List.all_eq_true.mp all_inputs_checked j (List.mem_range.mpr (by omega))
  simpa only [hj, ite_true] using h

/-- Actual prime-bin count coefficients for all stages of the fixed top436
production table. No count or fee upper bound is supplied as a premise. -/
theorem count_inputs_actual (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 436) :
    CountCertificate (logCost 1) (countRatio : ℝ) cap countScale j (countData j) := by
  have hd := inputs_actual 436 j hj (by omega) hu
  have hc := input_checked j hj hu
  simp only [inputCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hm, hmom⟩, hnonneg⟩ := hc
  refine ⟨hd.cost_eq, ?_, ?_, ?_⟩
  · by_cases h9 : j ≤ 9
    · simp only [countData, degree, h9, ite_true]
      rw [smallLengths_actual j hj h9]
      omega
    · right
      simp only [countData, degree, h9, ite_false, le_refl]
  · intro r hr
    exact rowNonnegative_sound _ _ hnonneg r hr
  · intro r hr
    apply scaled_choose_bound (oddBin 1 436 j) (countRatio : ℝ) countRatio_pos.le
      j countScale (masses.get j).toNat (degree j) (by decide) (coeffs.get j) hmom ?_ r hr
    apply (actual_scaled_card j hj hu).trans
    have ht := (Rat.cast_le (K := ℝ)).2 hm
    simpa only [Rat.cast_div, Rat.cast_natCast] using ht


/-- Reuse the frozen initial bound through 2173. The new band is the constant 1. -/
theorem initial_bound (k : ℕ) (hk : k ≤ cap) :
    (countRatio : ℝ)^k ≤ (initialRow.get k : ℝ)/(countScale : ℤ) := by
  have hq : (countRatio:ℝ) ≤ 1 := by norm_num [countRatio]
  by_cases h : k ≤ 2173
  · have he := splice_value 2173 k h Section4Integration.LinearProductionCount.initialRow
      Section4Integration.LinearProductionCount.initialRow (.leaf 1) (.leaf 1) true
    change (initialRow.get k) = Section4Integration.LinearProductionCount.initialRow.get k at he
    rw [he]
    exact Section4Integration.LinearProductionCount.initial_bound k h
  · have hg : 2173 ≤ k := by omega
    have hb : (2173+1).ble k = true := by simp only [Nat.ble_eq]; omega
    have he : initialRow.get k = 1 := by simp [initialRow, splice, Lean.RArray.get, hb]
    rw [he]
    have hp : (countRatio:ℝ)^(k-2173) ≤ 1 := pow_le_one₀ countRatio_pos.le hq
    calc
      (countRatio:ℝ)^k = (countRatio:ℝ)^2173 * (countRatio:ℝ)^(k-2173) := by
        rw [← pow_add, Nat.add_sub_of_le hg]
      _ ≤ (countRatio:ℝ)^2173 * 1 := mul_le_mul_of_nonneg_left hp (pow_nonneg countRatio_pos.le _)
      _ ≤ _ := by
        have hh := Section4Integration.LinearProductionCount.initial_bound 2173 (by decide)
        have hi : Section4Integration.LinearProductionCount.initialRow.get 2173 = 1 := by decide +kernel
        rw [hi] at hh
        simpa only [mul_one, countScale, Section4Integration.LinearProductionCount.countScale] using hh

/-- The actual ordered source, not a replacement by a shorter cutoff. -/
theorem count_stage_source (z : ℕ) (hz : z ≤ 436) :
    stagePrimes countData z = completeOddPrimes 1 z := by
  have hd : countData = logBins 1 1 436 degree
      (fun j => (coeffs.get j).get) (fun _ => 1) := by
    funext j
    simp only [countData, logBins, filteredBins, Section4Integration.CountRecovery416.completePrimes_one, oddBin]
  rw [hd, stagePrimes_eq_completePrimes 1 1 (by norm_num) 436 z hz,
    Section4Integration.CountRecovery416.completePrimes_one]
end
end Section4Integration.HighRange04.Count

import Section4Integration.HighRange08HalfBin
import Section4Integration.HighRange10QuarterError
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
namespace Section4Integration.HighRange10.Quarter
open Real Section4 Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.HighRange10.Tight Section4Integration.Linear80MiddleBins
open Section4Integration.LinearHighPrimeBins Section4Integration.WeightedCompanionHarmonic
open Section4Integration.Linear80Upper Section4Integration.LinearSharpCountInput
open Section4Integration.HighRange03 Section4Integration.HighRange07
noncomputable section

lemma harmonic_quarter_upper {a : ℝ} (ha : 200 ≤ a) (hb : a+1/4 ≤ 1500) :
    sourceHarmonics a (a+1/4) ≤ (1/a+1/(a+1/4) )/8+1/1000000000000 := by
  have hl := Section4Integration.Actual416.log_unit_bin_upper (a := 4*a) (by linarith)
  have hid : (4*a+1)/(4*a) = (a+1/4)/a := by ring
  rw [hid] at hl
  have heq : (1/(4*a)+1/(4*a+1))/2 = (1/a+1/(a+1/4))/8 := by
    field_simp
    <;> ring
  rw [heq] at hl
  have hea := exp_neg_half_small (a := a) ha
  have heb := exp_neg_half_small (a := a+1/4) (by linarith)
  have h1 := mul_le_mul (show a ≤ 1500 by linarith) hea
    (exp_pos _).le (by norm_num : (0:ℝ) ≤ 1500)
  have h2 := mul_le_mul hb heb (exp_pos _).le (by norm_num : (0:ℝ) ≤ 1500)
  have h3 := mul_le_mul hb hea (exp_pos _).le (by norm_num : (0:ℝ) ≤ 1500)
  have ht : thetaRadius a (a+1/4) ≤ 1/(10:ℝ)^12 := by
    unfold thetaRadius
    ring_nf at *
    linarith only [h1,h2,h3]
  rw [sourceHarmonics_eq_theta ha (by linarith) (by linarith)]
  norm_num at ht
  linarith only [hl,ht]

lemma prime_count_quarter_upper {a : ℝ} (ha : 200 ≤ a) (hb : a+1/4 ≤ 1500) :
    highPrimeCount a (a+1/4) ≤ (221200/1000000:ℝ)*exp (a+1/4)/a := by
  have hapos : 0 < a := by linarith
  have hE : 0 < exp (a+1/4) := exp_pos _
  have hEA : exp a ≤ exp (a+1/4) := exp_le_exp.mpr (by linarith)
  have hhalf : exp (1/2:ℝ) ≤ (1648722/1000000:ℝ) := by
    have hs : exp (1/2:ℝ)^2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    nlinarith only [hs, Real.exp_one_lt_d9, exp_pos (1/2:ℝ)]
  have hehalf : exp (1/4:ℝ) ≤ (1284026/1000000:ℝ) := by
    have hs : exp (1/4:ℝ)^2 = exp (1/2) := by rw [← exp_nat_mul]; norm_num
    nlinarith only [hs,hhalf,exp_pos (1/4:ℝ)]
  have hbase : exp (a+1/4) ≤ (1284026/1000000:ℝ)*exp a := by
    rw [exp_add]
    nlinarith only [mul_le_mul_of_nonneg_left hehalf (exp_pos a).le]
  have hs (x : ℝ) (hx : 200 ≤ x) : exp (x/2) ≤ exp x/(10:ℝ)^30 := by
    have h := mul_le_mul_of_nonneg_right (exp_neg_half_small hx) (exp_pos x).le
    have hid : exp (-x/2)*exp x = exp (x/2) := by rw [← exp_add]; congr 1; ring
    rw [hid] at h
    simpa only [div_mul_eq_mul_div, one_mul] using h
  have hsa := (hs a ha).trans (div_le_div_of_nonneg_right hEA (by positivity))
  have hsb := hs (a+1/4) (by linarith)
  have ha2 : a^2 ≤ (1500:ℝ)^2 := by nlinarith
  have hb2 : (a+1/4)^2 ≤ (1500:ℝ)^2 := by nlinarith
  have hpa := mul_le_mul hsa ha2 (sq_nonneg _) (by positivity : 0 ≤ exp (a+1/4)/(10:ℝ)^30)
  have hpb := mul_le_mul hsb hb2 (sq_nonneg _) (by positivity : 0 ≤ exp (a+1/4)/(10:ℝ)^30)
  unfold highPrimeCount
  apply (div_le_div_iff_of_pos_right hapos).mpr
  nlinarith only [hbase,hpa,hpb,hE]

/-- Quarter-width prime bin; original h=1 sieve and original cutoff are unchanged. -/
theorem cell_quarter_bin_upper (lo hi a g c M : ℝ) (top k : ℕ)
    (hhi0 : 0 ≤ hi) (ha : 201 ≤ a) (hb : a+1/4 ≤ 1500)
    (hg0 : 0 ≤ g) (hc0 : 0 ≤ c)
    (hg : normalizedGap (logCost 1) fullDensity true k (completeOddPrimes 1 top) ≤ g/1000000000000)
    (he : exp (a+1/4)*cellError true lo hi 1 top k (a+1/4) ≤ M*(c/1000000000000000000000000)) :
    cellBinUpper lo hi 1 top k a (a+1/4) ≤
      tightRationalBin (4*M*221200/1000000) (4*a) g c := by
  have herr0 := cellError_nonneg true (lo := lo) hhi0 1 top k (a+1/4)
  have hprime := mul_le_mul_of_nonneg_right (prime_count_quarter_upper (by linarith) hb) herr0
  have hfee : highPrimeCount a (a+1/4)*cellError true lo hi 1 top k (a+1/4) ≤
      (M*221200/1000000)*(c/1000000000000000000000000)/a := by
    calc
      _ ≤ ((221200/1000000:ℝ)/a)*(exp (a+1/4)*cellError true lo hi 1 top k (a+1/4)) := by
        convert hprime using 1 <;> ring
      _ ≤ ((221200/1000000:ℝ)/a)*(M*(c/1000000000000000000000000)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hh0 : 0 ≤ sourceHarmonics a (a+1/4) := by
    simpa using (finite_prime_reciprocal (D := ∅) (by linarith : 200 < a)
      (by linarith : a ≤ a+1/4) (by linarith : a+1/4 ≤ a+2) (by simp))
  have hru : reciprocalInflation a ≤ 1+1/1000000000000 := by
    convert reciprocal_unit_upper (by linarith : (200:ℝ) ≤ a) using 1 <;> norm_num
  have hhu := harmonic_quarter_upper (by linarith : (200:ℝ) ≤ a) hb
  have hr0 := reciprocalInflation_nonneg (by linarith : 0 < a)
  have hm :
      (1+normalizedGap (logCost 1) fullDensity true k (completeOddPrimes 1 top))*reciprocalInflation a*sourceHarmonics a (a+1/4) ≤
      (1+g/1000000000000)*(1+1/1000000000000)*((1/a+1/(a+1/4) )/8+1/1000000000000) := by
    calc
      _ ≤ (1+g/1000000000000)*reciprocalInflation a*sourceHarmonics a (a+1/4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hg) hr0) hh0
      _ ≤ (1+g/1000000000000)*(1+1/1000000000000)*sourceHarmonics a (a+1/4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hru (by positivity)) hh0
      _ ≤ _ := mul_le_mul_of_nonneg_left hhu (by positivity)
  have hid : tightRationalBin (4*M*221200/1000000) (4*a) g c =
      ((1+g/1000000000000)*(1+1/1000000000000)*((1/a+1/(a+1/4) )/8+1/1000000000000) +
      (M*221200/1000000)*(c/1000000000000000000000000)/a)/2 := by
    unfold tightRationalBin
    field_simp
    <;> ring
  rw [hid]
  unfold cellBinUpper
  linarith only [hm,hfee]

/-- The entire rational bound is kernel-checked by the old integer-certificate form. -/
theorem certified_quarter_bin_upper (lo hi M : ℝ) (n top k : ℕ) (fee g c u : ℤ)
    (hhi : 0 ≤ hi) (ha : 804 ≤ n) (hb : n+1 ≤ 6000)
    (hfee : M*221200 ≤ (fee:ℝ)*1000000) (hcert : BinCert n (4*fee) g c u)
    (hg : normalizedGap (logCost 1) fullDensity true k (completeOddPrimes 1 top) ≤ (g:ℝ)/1000000000000)
    (he : exp ((n:ℝ)/4+1/4)*cellError true lo hi 1 top k ((n:ℝ)/4+1/4) ≤ M*((c:ℝ)/1000000000000000000000000)) :
    cellBinUpper lo hi 1 top k ((n:ℝ)/4) ((n:ℝ)/4+1/4) ≤ (u:ℝ)/1000000000000 := by
  have hn : (804:ℝ) ≤ n := by exact_mod_cast ha
  have hn1 : (n:ℝ)+1 ≤ 6000 := by exact_mod_cast hb
  have hg0 : 0 ≤ (g:ℝ) := by exact_mod_cast hcert.1
  have hc0 : 0 ≤ (c:ℝ) := by exact_mod_cast hcert.2.1
  have hbin := cell_quarter_bin_upper lo hi ((n:ℝ)/4) g c M top k hhi (by linarith) (by linarith) hg0 hc0 hg he
  have hmono : tightRationalBin (4*M*221200/1000000) (4*((n:ℝ)/4)) g c ≤ tightRationalBin (4*fee) n g c := by
    have heq : 4*((n:ℝ)/4) = n := by ring
    rw [heq]
    unfold tightRationalBin
    have hf : 4*M*221200/1000000 ≤ 4*(fee:ℝ) := by linarith only [hfee]
    gcongr
  have hrat : tightRationalBin (4*fee) n g c ≤ (u:ℝ)/1000000000000 := by
    apply tight_rational_middle_bound (4*fee) n g c u (by linarith)
    exact_mod_cast hcert.2.2.2
  exact hbin.trans (hmono.trans hrat)
end
end Section4Integration.HighRange10.Quarter

import Section4.PlainMiddle167Upper61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainOrdinary167Upper61Bands
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section

/-- Positive integer witnesses built from three exact prime powers.  All three
logarithm bounds come from kernel-checked directed enclosures. -/
theorem sqrt_lower_from_three_powers (N a b e : ℕ) (L w : ℝ)
    (hlo : L ≤ Real.log (N:ℝ)) (hL : 43 ≤ L) (hw : 0 ≤ w)
    (hcost : (a:ℝ)*(1098612289/1000000000)+(b:ℝ)*(693147181/1000000000)+
      (e:ℝ)*(1609437913/1000000000) ≤ L)
    (hpower : w^2 ≤ (3:ℝ)^a*2^b*5^e) : w ≤ Real.sqrt N := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (OrdinaryLowerNumerical.positive_N N (by linarith))
  have h3' := (PrunedFirstCellLogs.table_log_enclosure (0 : Fin 19)).2
  norm_num [PrunedFirstCellLogs.tablePrime, PrunedFirstCellLogs.tableUpper,
    PrunedFirstCellLogs.tableLogHi, PrunedConductorRounding.sourceScale] at h3'
  have h3 : Real.log 3 ≤ (1098612289:ℝ)/1000000000 := by linarith
  have h2 : Real.log 2 ≤ (693147181:ℝ)/1000000000 := by linarith [Real.log_two_lt_d9]
  have h5' := (PrunedFirstCellLogs.table_log_enclosure (1 : Fin 19)).2
  norm_num [PrunedFirstCellLogs.tablePrime, PrunedFirstCellLogs.tableUpper,
    PrunedFirstCellLogs.tableLogHi, PrunedConductorRounding.sourceScale] at h5'
  have h5 : Real.log 5 ≤ (1609437913:ℝ)/1000000000 := by linarith
  have hc : Real.log ((3:ℝ)^a*2^b*5^e) ≤ Real.log (N:ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    exact (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h3 (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity)))
      (mul_le_mul_of_nonneg_left h5 (by positivity))).trans (hcost.trans hlo)
  have hN := (Real.log_le_log_iff (by positivity) hn).mp hc
  have hs := Real.sq_sqrt hn.le
  have hs0 := Real.sqrt_nonneg (N:ℝ)
  have hw2 := hpower.trans hN
  nlinarith only [hs, hs0, hw2, hw]

theorem sqrt_lower_band0 (N : ℕ) (hlo : 15360/256 ≤ Real.log (N:ℝ)) :
    (10682980000000:ℝ) ≤ Real.sqrt N := by
  exact sqrt_lower_from_three_powers N 12 42 11 (15360/256) 10682980000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A shared bound on the original source, independent of printed targets. -/
theorem ordinary_lower_band0 {N : ℕ} (he : Even N)
    (hlo : 15360/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (176297000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle167Upper61.ordinary_lower_of_sqrt he (by linarith) hhi 10682980000000
    (by norm_num) (sqrt_lower_band0 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band1 (N : ℕ) (hlo : 15376/256 ≤ Real.log (N:ℝ)) :
    (11022700000000:ℝ) ≤ Real.sqrt N := by
  exact sqrt_lower_from_three_powers N 5 23 24 (15376/256) 11022700000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A shared bound on the original source, independent of printed targets. -/
theorem ordinary_lower_band1 {N : ℕ} (he : Even N)
    (hlo : 15376/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (177127000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle167Upper61.ordinary_lower_of_sqrt he (by linarith) hhi 11022700000000
    (by norm_num) (sqrt_lower_band1 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band2 (N : ℕ) (hlo : 15386/256 ≤ Real.log (N:ℝ)) :
    (11240850000000:ℝ) ≤ Real.sqrt N := by
  exact sqrt_lower_from_three_powers N 23 34 7 (15386/256) 11240850000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A shared bound on the original source, independent of printed targets. -/
theorem ordinary_lower_band2 {N : ℕ} (he : Even N)
    (hlo : 15386/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (177633000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle167Upper61.ordinary_lower_of_sqrt he (by linarith) hhi 11240850000000
    (by norm_num) (sqrt_lower_band2 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band3 (N : ℕ) (hlo : 15392/256 ≤ Real.log (N:ℝ)) :
    (11374940000000:ℝ) ≤ Real.sqrt N := by
  exact sqrt_lower_from_three_powers N 23 41 4 (15392/256) 11374940000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A shared bound on the original source, independent of printed targets. -/
theorem ordinary_lower_band3 {N : ℕ} (he : Even N)
    (hlo : 15392/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (177934000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle167Upper61.ordinary_lower_of_sqrt he (by linarith) hhi 11374940000000
    (by norm_num) (sqrt_lower_band3 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band4 (N : ℕ) (hlo : 15396/256 ≤ Real.log (N:ℝ)) :
    (11461590000000:ℝ) ≤ Real.sqrt N := by
  exact sqrt_lower_from_three_powers N 16 8 23 (15396/256) 11461590000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A shared bound on the original source, independent of printed targets. -/
theorem ordinary_lower_band4 {N : ℕ} (he : Even N)
    (hlo : 15396/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (178126000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle167Upper61.ordinary_lower_of_sqrt he (by linarith) hhi 11461590000000
    (by norm_num) (sqrt_lower_band4 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band5 (N : ℕ) (hlo : 15398/256 ≤ Real.log (N:ℝ)) :
    (11506030000000:ℝ) ≤ Real.sqrt N := by
  exact sqrt_lower_from_three_powers N 25 10 16 (15398/256) 11506030000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A shared bound on the original source, independent of printed targets. -/
theorem ordinary_lower_band5 {N : ℕ} (he : Even N)
    (hlo : 15398/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (178222000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle167Upper61.ordinary_lower_of_sqrt he (by linarith) hhi 11506030000000
    (by norm_num) (sqrt_lower_band5 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band6 (N : ℕ) (hlo : 15400/256 ≤ Real.log (N:ℝ)) :
    (11553520000000:ℝ) ≤ Real.sqrt N := by
  exact sqrt_lower_from_three_powers N 7 13 27 (15400/256) 11553520000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A shared bound on the original source, independent of printed targets. -/
theorem ordinary_lower_band6 {N : ℕ} (he : Even N)
    (hlo : 15400/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (178325000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle167Upper61.ordinary_lower_of_sqrt he (by linarith) hhi 11553520000000
    (by norm_num) (sqrt_lower_band6 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

end
end Section4.PlainOrdinary167Upper61Bands

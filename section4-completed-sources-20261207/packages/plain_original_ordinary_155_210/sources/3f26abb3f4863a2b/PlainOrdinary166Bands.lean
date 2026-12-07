import Section4.PlainMiddle166
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainOrdinary166Bands
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section

/-- A small reusable integer-power witness converts a directed log bound into
an actual square-root lower bound. Powers and costs are kernel checked. -/
theorem sqrt_lower_from_powers (N a b : ℕ) (L w : ℝ)
    (hlo : L ≤ Real.log (N:ℝ)) (hL : 43 ≤ L) (hw : 0 ≤ w)
    (hcost : (a:ℝ)*(1098612289/1000000000)+(b:ℝ)*(693147181/1000000000) ≤ L)
    (hpower : w^2 ≤ (3:ℝ)^a*2^b) : w ≤ Real.sqrt N := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (OrdinaryLowerNumerical.positive_N N (by linarith))
  have h3' := (PrunedFirstCellLogs.table_log_enclosure (0 : Fin 19)).2
  norm_num [PrunedFirstCellLogs.tablePrime, PrunedFirstCellLogs.tableUpper,
    PrunedFirstCellLogs.tableLogHi, PrunedConductorRounding.sourceScale] at h3'
  have h3 : Real.log 3 ≤ (1098612289:ℝ)/1000000000 := by linarith
  have h2 : Real.log 2 ≤ (693147181:ℝ)/1000000000 := by linarith [Real.log_two_lt_d9]
  have hc : Real.log ((3:ℝ)^a*2^b) ≤ Real.log (N:ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact (add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity))).trans (hcost.trans hlo)
  have hN := (Real.log_le_log_iff (by positivity) hn).mp hc
  have hs := Real.sq_sqrt hn.le
  have hs0 := Real.sqrt_nonneg (N:ℝ)
  have hw2 := hpower.trans hN
  nlinarith only [hs, hs0, hw2, hw]

theorem sqrt_lower_band0 (N : ℕ) (hlo : 15221/256 ≤ Real.log (N:ℝ)) :
    (8134000000000:ℝ) ≤ Real.sqrt N := by
  exact sqrt_lower_from_powers N 15 62 (15221/256) 8134000000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A common numerical bound, independent of original printed targets. -/
theorem ordinary_lower_band0 {N : ℕ} (he : Even N)
    (hlo : 15221/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    (174442000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (166/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle166.ordinary_lower_of_sqrt he (by linarith) hhi 8134000000000
    (by norm_num) (sqrt_lower_band0 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band1 (N : ℕ) (hlo : 15263/256 ≤ Real.log (N:ℝ)) :
    (8805000000000:ℝ) ≤ Real.sqrt N := by
  exact sqrt_lower_from_powers N 53 2 (15263/256) 8805000000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A common numerical bound, independent of original printed targets. -/
theorem ordinary_lower_band1 {N : ℕ} (he : Even N)
    (hlo : 15263/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    (177075000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (166/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle166.ordinary_lower_of_sqrt he (by linarith) hhi 8805000000000
    (by norm_num) (sqrt_lower_band1 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band2 (N : ℕ) (hlo : 15296/256 ≤ Real.log (N:ℝ)) :
    (9393000000000:ℝ) ≤ Real.sqrt N := by
  exact sqrt_lower_from_powers N 14 64 (15296/256) 9393000000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A common numerical bound, independent of original printed targets. -/
theorem ordinary_lower_band2 {N : ℕ} (he : Even N)
    (hlo : 15296/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    (179073000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (166/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle166.ordinary_lower_of_sqrt he (by linarith) hhi 9393000000000
    (by norm_num) (sqrt_lower_band2 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

end
end Section4.PlainOrdinary166Bands

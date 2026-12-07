import Section4Integration.HighRange10TightTransport
import Section4Integration.HighRange07Ledger
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
namespace Section4Integration.HighRange10.Quarter
open Section4.OrdinaryLowerMain Section4.FiniteRosser
open Real Section4 Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison Section4.OrdinaryLowerParametric
open Section4Integration.Linear80Upper Section4Integration.HighRange10.Tight
open Section4Integration.Linear80MiddleBins Section4Integration.LinearHighCorrections
open Section4Integration.HighRange03
open scoped BigOperators
noncomputable section

/-- Exact quarter-grid partition of the original source. Sieve spacing stays one. -/
theorem middle_quarter_grid (N : ℕ) (top m : ℕ) :
    middleDebit false N (exp (top:ℝ)) (exp ((top:ℝ)+(m:ℝ)/4)) =
      ∑ i ∈ Finset.range m, binDebit N (exp (top:ℝ))
        ((top:ℝ)+(i:ℝ)/4) ((top:ℝ)+(i:ℝ)/4+1/4) := by
  have H := middleDebit_grid N (1/4) (by norm_num) (4*top) m
  have h0 : (1/4:ℝ)*((4*top:ℕ):ℝ) = top := by push_cast; ring
  have h1 : (1/4:ℝ)*(((4*top:ℕ):ℝ)+m) = (top:ℝ)+(m:ℝ)/4 := by push_cast; ring
  have h2 (i : ℕ) : (1/4:ℝ)*(((4*top:ℕ):ℝ)+i) = (top:ℝ)+(i:ℝ)/4 := by push_cast; ring
  have h3 (i : ℕ) : (1/4:ℝ)*(((4*top:ℕ):ℝ)+i+1) = (top:ℝ)+(i:ℝ)/4+1/4 := by push_cast; ring
  simpa only [h0,h1,h2,h3] using H

theorem middle_quarter_upper {N : ℕ} (hN : 0 < N)
    (lo hi : ℝ) (hlo0 : 42.83 ≤ lo) (hlo : lo ≤ log (N:ℝ)) (hhi : log (N:ℝ) ≤ hi)
    (top m : ℕ) (K : ℕ → ℕ) (hz : 200 < (top:ℝ))
    (hlevel : ∀ i ∈ Finset.range m, (top:ℝ)+(i:ℝ)/4+1/4+(K i:ℝ) ≤ (3/5:ℝ)*lo) :
    middleDebit false N (exp (top:ℝ)) (exp ((top:ℝ)+(m:ℝ)/4)) /
      normalizingMass false N (exp (top:ℝ)) ≤
      ∑ i ∈ Finset.range m, cellBinUpper lo hi 1 top (K i)
        ((top:ℝ)+(i:ℝ)/4) ((top:ℝ)+(i:ℝ)/4+1/4) := by
  rw [middle_quarter_grid,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi'
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hu := Section4Integration.HighRange10.Tight.binDebit_upper hN (hlo0.trans hlo)
    1 (by norm_num) top (K i)
    (a := (top:ℝ)+(i:ℝ)/4) (b := (top:ℝ)+(i:ℝ)/4+1/4)
    (by linarith) (by linarith) (by linarith) (by nlinarith)
    (by have := hlevel i hi'; nlinarith only [this,hlo])
  simp only [one_mul] at hu
  exact hu.trans (binUpper_le_cell hN (by linarith) hlo hhi 1 top (K i)
    (by linarith) (by linarith))

/-- Full original ordinary lower bound, with every quarter bin and correction paid. -/
theorem ordinary_from_paid_quarter_ledger {N : ℕ} (hN : 0 < N) (he : Even N)
    (lo hi target G E U : ℝ) (top k m : ℕ) (K : ℕ → ℕ)
    (hlo0 : 42.83 ≤ lo) (hlo : lo ≤ log (N:ℝ)) (hhi : log (N:ℝ) ≤ hi)
    (hhi5 : hi ≤ 5000) (hk : top ≤ k) (hz : 200 < (top:ℝ))
    (hzlevel : 2*(top:ℝ) ≤ lo) (hmain : (k:ℝ) ≤ (3/5:ℝ)*lo)
    (hlevel : ∀ i ∈ Finset.range m, (top:ℝ)+(i:ℝ)/4+1/4+(K i:ℝ) ≤ (3/5:ℝ)*lo)
    (hgap : normalizedGap (logCost 1) fullDensity false k (completeOddPrimes 1 top) ≤ G)
    (herr : cellError false lo hi 1 top k 0 ≤ E)
    (hmiddle : (∑ i ∈ Finset.range m, cellBinUpper lo hi 1 top (K i)
      ((top:ℝ)+(i:ℝ)/4) ((top:ℝ)+(i:ℝ)/4+1/4)) ≤ U)
    (hpaid : target ≤ 1-G-E-U-1/1000000000000000000000000) :
    target ≤ ordinaryPrimeSum false N (exp (top:ℝ)) (exp ((top:ℝ)+(m:ℝ)/4)) /
      normalizingMass false N (exp (top:ℝ)) := by
  have hf := normalized_fee_le_cell false hN (by linarith only [hlo0]) hlo hhi 1 top k 0
  simp only [zero_add,one_mul] at hf
  have hm := middle_quarter_upper hN lo hi hlo0 hlo hhi top m K hz hlevel
  have hc := linear_corrections_exp_cutoff hN he 1 top (by simpa using hz.le)
    (by simpa using hzlevel.trans hlo) (hhi.trans hhi5)
  have hr := ordinary_lower_full_table hN he (hlo0.trans hlo) 1 (by norm_num) top k hk
    (by simp only [one_mul]; nlinarith only [hmain,hlo]) (exp ((top:ℝ)+(m:ℝ)/4))
  change 1 - _ - (rosserCount (logCost 1) false k (completeOddPrimes 1 top) * _ * _ + _ + _ + _) / _ ≤ _ at hr
  simp only [add_div,one_mul] at hr hc
  linarith only [hf,hm,hc,hr,hgap,herr,hmiddle,hpaid]
end
end Section4Integration.HighRange10.Quarter

import Section4Integration.HighRange04CountInputs
import Section4Integration.Actual416GapBridge
import Section4Integration.LinearFiniteFast
import Section4Integration.HighRange01Error
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
namespace Section4Integration.HighRange04
open Section4 Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearFiniteInputs Section4Integration.Linear80Upper
open Section4Integration.LinearPsiSieveBins
open Section4.RosserBinGap
open Section4Integration.Linear80ReservedCell Section4Integration.Linear80Middle
open Section4Integration.LinearProductionEuler
noncomputable section

theorem gap_source (z : ℕ) (hz : z ≤ 436) :
    stagePrimes (binData 436) z = completeOddPrimes 1 z := by
  have hs (n : ℕ) : stagePrimes (binData 436) n = stagePrimes Count.countData n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [stagePrimes]; rw [ih]; rfl
  rw [hs, Count.count_stage_source z hz]

theorem gap_base (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 416) ≤
      (table capacity Section4Integration.LinearProductionGap.upper_416
        Section4Integration.LinearProductionGap.lower_416 b k : ℝ)/scale := by
  rw [gap_source 416 (by decide)]
  exact Section4Integration.Actual416.actual_gap_all b k

theorem gap_forward (j : ℕ) (hj : j+1 ≤ 436) (u l v w : Row)
    (hn : ∀ b (k : Fin (capacity+1)), 0 ≤ table capacity u l b k)
    (hp : ∀ b (k : Fin (capacity+1)),
      normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) j) ≤
        (table capacity u l b k : ℝ)/scale)
    (hs : tableStep capacity scale (j+1) (binData 436 (j+1)) (table capacity u l) = table capacity v w) :
    ∀ b (k : Fin (capacity+1)),
      normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) (j+1)) ≤
        (table capacity v w b k : ℝ)/scale := by
  have hd := inputs_actual 436 (j+1) (by omega) hj hj
  have hv : 0 < eulerVolume primeDensity (stagePrimes (binData 436) j) := by
    rw [gap_source j (by omega)]
    exact full_euler_pos _ _
  intro b k
  have h := tableStep_sound (logCost 1) primeDensity capacity (j+1) (by omega) scale
    (by decide) (binData 436 (j+1)) hd (table capacity u l)
    (stagePrimes (binData 436) j) hv hn hp b k
  rw [hs] at h
  exact h

theorem euler_forward (j : ℕ) (hj : j+1 ≤ 436) (r s : ℤ)
    (hr : 0 ≤ r) (hL : 0 ≤ (binData 436 (j+1)).survival)
    (ha : (binData 436 (j+1)).degree ≠ 0)
    (hc : s*scale ≤ r*(binData 436 (j+1)).survival)
    (hp : (r:ℝ)/1000000000000000000000000 ≤ eulerVolume primeDensity (stagePrimes (binData 436) j)) :
    (s:ℝ)/1000000000000000000000000 ≤ eulerVolume primeDensity (stagePrimes (binData 436) (j+1)) := by
  have hd := inputs_actual 436 (j+1) (by omega) hj hj
  have hb := hd.survival_bound ha
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hrr : (0:ℝ) ≤ r := by exact_mod_cast hr
  have hlr : (0:ℝ) ≤ (binData 436 (j+1)).survival := by exact_mod_cast hL
  have hv : 0 ≤ eulerVolume primeDensity (stagePrimes (binData 436) j) :=
    (div_nonneg hrr (by norm_num)).trans hp
  have hn : (s:ℝ)*scale ≤ r*(binData 436 (j+1)).survival := by exact_mod_cast hc
  have hround : (s:ℝ)/1000000000000000000000000 ≤
      ((r:ℝ)/1000000000000000000000000)*((binData 436 (j+1)).survival/scale) := by
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) hs)).mpr
    nlinarith only [hn]
  rw [stagePrimes, eulerVolume_append, mul_comm]
  exact hround.trans (mul_le_mul hp hb (div_nonneg hlr hs.le) hv)

end
end Section4Integration.HighRange04

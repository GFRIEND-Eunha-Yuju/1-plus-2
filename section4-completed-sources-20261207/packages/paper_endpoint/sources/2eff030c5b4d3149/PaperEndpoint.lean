import Section4.StrategyResults

/-! Uniform endpoint budget for the actual paper strategies.  The finite
checks constrain every original switch and the original ordinary z cutoff.
This module proves only the endpoint piece, not either main analytic budget. -/
namespace Section4Integration.PaperEndpoint
open Section4 Section4.Strategy
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def checkEndpointEntry (e : Entry) : Bool :=
  decide (43 * endpointScale ≤ e.cell.lo ∧ 1 ≤ e.cell.endpoint ∧
    0 < e.strategy.stepDen ∧
    6 * e.strategy.zIndex * e.strategy.stepNum * endpointScale ≤
      e.cell.lo * e.strategy.stepDen) &&
  e.strategy.switches.all (fun t => decide
    (6 * t.cutoffIndex * e.strategy.stepNum * endpointScale ≤
      e.cell.lo * e.strategy.stepDen))

theorem all_endpoint_entries_checked :
    paperStrategies.all checkEndpointEntry = true := by decide

theorem lookup_endpoint_checked (c : Cell) (es : List Entry)
    (hc : c ∈ es.map Entry.cell) (hs : es.all checkEndpointEntry = true) :
    checkEndpointEntry ⟨c, lookup c es⟩ = true := by
  induction es with
  | nil => simp at hc
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    by_cases he : e.cell = c
    · have heq : Entry.mk c e.strategy = e := by cases e; simp_all
      simpa only [lookup, if_pos he, heq] using hs.1
    · have hne : c ≠ e.cell := Ne.symm he
      have htail : c ∈ es.map Entry.cell := by
        simpa only [List.map_cons, List.mem_cons, hne, false_or] using hc
      simpa [lookup, he] using ih htail hs.2

theorem paper_endpoint_checked (c : Cell) (hc : c ∈ paperCells) :
    checkEndpointEntry ⟨c, paperStrategy c⟩ = true := by
  apply lookup_endpoint_checked
  · simpa only [paperStrategies_match_cells] using hc
  · exact all_endpoint_entries_checked

theorem paper_base_bounds (c : Cell) (hc : c ∈ paperCells) :
    43 * endpointScale ≤ c.lo ∧ 1 ≤ c.endpoint ∧
    0 < (paperStrategy c).stepDen ∧
    6 * (paperStrategy c).zIndex * (paperStrategy c).stepNum * endpointScale ≤
      c.lo * (paperStrategy c).stepDen := by
  have h := paper_endpoint_checked c hc
  simp only [checkEndpointEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem paper_log_lower {c : Cell} (hc : c ∈ paperCells) {N : ℕ}
    (hN : InCell c N) : 43 ≤ Real.log (N : ℝ) := by
  have hlo : (43:ℝ) * endpointScale ≤ c.lo := by
    exact_mod_cast (paper_base_bounds c hc).1
  have hin : (c.lo:ℝ) ≤ (endpointScale:ℝ) * Real.log (N:ℝ) := hN.1
  norm_num [endpointScale] at hlo hin
  have hlo' : (11008:ℝ) ≤ c.lo := by exact_mod_cast hlo
  linarith

theorem index_step_le_sixth {c : Cell} {s : SourceStrategy} {k N : ℕ}
    (hd : 0 < s.stepDen)
    (hk : 6 * k * s.stepNum * endpointScale ≤ c.lo * s.stepDen)
    (hN : InCell c N) : (k:ℝ) * s.step ≤ Real.log (N:ℝ) / 6 := by
  have hd' : (0:ℝ) < s.stepDen := by exact_mod_cast hd
  have hk' : (6:ℝ) * k * s.stepNum * endpointScale ≤ (c.lo:ℝ) * s.stepDen := by
    exact_mod_cast hk
  have hin : (c.lo:ℝ) ≤ (endpointScale:ℝ) * Real.log (N:ℝ) := hN.1
  have hm := mul_le_mul_of_nonneg_right hin hd'.le
  dsimp only [SourceStrategy.step]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd').mpr
  norm_num [endpointScale] at hk' hm
  nlinarith

theorem paper_z_le_sixth {c : Cell} (hc : c ∈ paperCells) {N : ℕ}
    (hN : InCell c N) : paperZ c ≤ Real.exp (Real.log (N:ℝ) / 6) := by
  apply Real.exp_le_exp.mpr
  exact index_step_le_sixth (paper_base_bounds c hc).2.2.1
    (paper_base_bounds c hc).2.2.2 hN

theorem paper_switch_le_sixth {c : Cell} (hc : c ∈ paperCells)
    {t : SwitchChoice} (ht : t ∈ (paperStrategy c).switches) {N : ℕ}
    (hN : InCell c N) :
    Real.exp ((t.cutoffIndex:ℝ) * (paperStrategy c).step) ≤
      Real.exp (Real.log (N:ℝ) / 6) := by
  have hh := paper_endpoint_checked c hc
  simp only [checkEndpointEntry, Bool.and_eq_true] at hh
  have hk := List.all_eq_true.mp hh.2 t ht
  simp only [decide_eq_true_eq] at hk
  exact Real.exp_le_exp.mpr
    (index_step_le_sixth (paper_base_bounds c hc).2.2.1 hk hN)

theorem consecutive_product (k : ℕ) :
    (∏ p ∈ Finset.Icc 3 (k+2), sieveFactor p) = 1 / ((k:ℝ)+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega,
      Finset.prod_Icc_succ_top (by omega : 3 ≤ (k+2)+1), ih]
    simp only [sieveFactor, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have h1 : (k:ℝ)+1 ≠ 0 := by positivity
    have h2 : (k:ℝ)+2 ≠ 0 := by positivity
    have h2r : 2+(k:ℝ) ≠ 0 := by positivity
    field_simp [h1, h2, h2r] <;> ring

theorem eulerProduct_ge_inverse (N : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    1 / (2*z) ≤ eulerProduct N z := by
  have hs : sievingPrimes N z ⊆ Finset.Icc 3 (⌊z⌋₊+2) := by
    intro p hp
    obtain ⟨_,hp3,hpz,_⟩ := mem_sievingPrimes.mp hp
    exact Finset.mem_Icc.mpr ⟨hp3, by have := Nat.le_floor hpz; omega⟩
  have hp := Finset.prod_le_prod_of_subset_of_le_one₀ hs
    (fun p hp => (sieveFactor_pos (Finset.mem_Icc.mp hp).1).le)
    (fun p hp _ => sieveFactor_le_one (Finset.mem_Icc.mp hp).1)
  rw [consecutive_product] at hp
  have hf : (⌊z⌋₊:ℝ) ≤ z := Nat.floor_le (by linarith)
  have hb : (0:ℝ) < (⌊z⌋₊:ℝ)+1 := by positivity
  exact (one_div_le_one_div_of_le hb (by linarith : (⌊z⌋₊:ℝ)+1 ≤ 2*z)).trans hp

theorem mass_ge_sixth (q : Bool) {N : ℕ} {z : ℝ}
    (hN : 0 < N) (hz : 1 ≤ z)
    (hzE : z ≤ Real.exp (Real.log (N:ℝ)/6)) :
    (N:ℝ) / (12*Real.exp (Real.log (N:ℝ)/6)) ≤ normalizingMass q N z := by
  have hE : 0 < Real.exp (Real.log (N:ℝ)/6) := Real.exp_pos _
  have hz0 : 0 < 2*z := by linarith
  have hv : 1 / (2*Real.exp (Real.log (N:ℝ)/6)) ≤ eulerProduct N z :=
    (one_div_le_one_div_of_le hz0 (by linarith)).trans (eulerProduct_ge_inverse N hz)
  have hnn : (0:ℝ) ≤ (N:ℝ)/6 := by positivity
  have hm := mul_le_mul_of_nonneg_left hv hnn
  have heq : (N:ℝ)/6 * (1/(2*Real.exp (Real.log (N:ℝ)/6))) =
      (N:ℝ)/(12*Real.exp (Real.log (N:ℝ)/6)) := by ring
  rw [heq] at hm
  cases q
  · simp only [normalizingMass, Bool.false_eq_true, ↓reduceIte]
    have hv0 := (eulerProduct_pos N z).le
    nlinarith
  · exact hm

theorem endpoint_decay_base : (12:ℝ)*43*Real.exp (-86/3) ≤ 1/1000000000 := by
  have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 5
  have hb : (27/10:ℝ) ≤ Real.exp (1:ℝ) := by
    norm_num [Finset.sum_range_succ] at ht
    linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) hb 28
  have hexp : Real.exp (28:ℝ) = Real.exp (1:ℝ)^28 := by
    simpa using Real.exp_nat_mul (1:ℝ) 28
  have hlarge : (516000000000:ℝ) ≤ Real.exp (86/3:ℝ) := by
    calc
      (516000000000:ℝ) ≤ (27/10:ℝ)^28 := by norm_num
      _ ≤ Real.exp (1:ℝ)^28 := hp
      _ = Real.exp (28:ℝ) := hexp.symm
      _ ≤ Real.exp (86/3:ℝ) := Real.exp_le_exp.mpr (by norm_num)
  have hdiv : (516:ℝ) / Real.exp (86/3:ℝ) ≤ 1/1000000000 := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    nlinarith
  rw [show (-86/3:ℝ) = -(86/3) by ring, Real.exp_neg]
  convert hdiv using 1 <;> ring

theorem endpoint_decay {L : ℝ} (hL : 43 ≤ L) :
    12*L*Real.exp (-2*L/3) ≤ (1/1000000000:ℝ) := by
  have h := mul_exp_neg_half_le_of_two_le
    (a := (172/3:ℝ)) (L := 4*L/3) (by norm_num) (by linarith)
  rw [show -(4*L/3)/2 = -2*L/3 by ring] at h
  have hb := endpoint_decay_base
  ring_nf at h hb ⊢
  nlinarith

theorem normalized_endpoint_le (q : Bool) {N T : ℕ} {z : ℝ}
    (hL : 43 ≤ Real.log (N:ℝ)) (hz : 1 ≤ z)
    (hzE : z ≤ Real.exp (Real.log (N:ℝ)/6))
    (hTE : (T:ℝ) ≤ Real.exp (Real.log (N:ℝ)/6)) :
    Real.log (N:ℝ) * (T:ℝ) / normalizingMass q N z ≤ (1/1000000000:ℝ) := by
  have hN : 0 < N := nat_pos_of_log_ge_43 hL
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hE := Real.exp_pos (Real.log (N:ℝ)/6)
  have hmass := normalizingMass_pos q hN z
  have hden : 0 < (N:ℝ)/(12*Real.exp (Real.log (N:ℝ)/6)) := by positivity
  have hm := mass_ge_sixth q hN hz hzE
  have hnum := mul_le_mul_of_nonneg_left hTE (by linarith : 0 ≤ Real.log (N:ℝ))
  have hratio : Real.log (N:ℝ) * (T:ℝ) / normalizingMass q N z ≤
      (Real.log (N:ℝ)*Real.exp (Real.log (N:ℝ)/6)) /
        ((N:ℝ)/(12*Real.exp (Real.log (N:ℝ)/6))) := by
    apply (div_le_div_iff₀ hmass hden).mpr
    exact mul_le_mul hnum hm hden.le (by positivity)
  have he : Real.exp (Real.log (N:ℝ)/6) * Real.exp (Real.log (N:ℝ)/6) / (N:ℝ) =
      Real.exp (-2*Real.log (N:ℝ)/3) := by
    nth_rw 3 [← Real.exp_log hNr]
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have heq : (Real.log (N:ℝ)*Real.exp (Real.log (N:ℝ)/6)) /
        ((N:ℝ)/(12*Real.exp (Real.log (N:ℝ)/6))) =
      12*Real.log (N:ℝ)*Real.exp (-2*Real.log (N:ℝ)/3) := by
    rw [← he]
    field_simp
    <;> ring
  exact (hratio.trans_eq heq).trans (endpoint_decay hL)

/-- Every original switch cutoff, with the original normalizing Euler product. -/
theorem paper_endpoint_bound {c : Cell} (hc : c ∈ paperCells)
    {t : SwitchChoice} (ht : t ∈ (paperStrategy c).switches)
    {N T : ℕ} (hN : InCell c N)
    (hT : (T:ℝ) ≤ Real.exp ((t.cutoffIndex:ℝ)*(paperStrategy c).step)) :
    Real.log (N:ℝ)*(T:ℝ) / normalizingMass (quadraticCell c) N (paperZ c) ≤
      (c.endpoint:ℝ)/valueScale := by
  have h := normalized_endpoint_le (quadraticCell c) (paper_log_lower hc hN)
    (paperZ_ge_one c hc) (paper_z_le_sixth hc hN)
    (hT.trans (paper_switch_le_sixth hc ht hN))
  have hep : (1:ℝ) ≤ c.endpoint := by exact_mod_cast (paper_base_bounds c hc).2.1
  apply h.trans
  change (1:ℝ)/1000000000 ≤ (c.endpoint:ℝ)/1000000000
  exact div_le_div_of_nonneg_right hep (by norm_num)

/-- The natural floor used by the actual switched source is covered directly. -/
theorem paper_floor_endpoint_bound {c : Cell} (hc : c ∈ paperCells)
    {t : SwitchChoice} (ht : t ∈ (paperStrategy c).switches)
    {N : ℕ} (hN : InCell c N) :
    Real.log (N:ℝ)*(⌊Real.exp ((t.cutoffIndex:ℝ)*(paperStrategy c).step)⌋₊:ℝ) /
      normalizingMass (quadraticCell c) N (paperZ c) ≤ (c.endpoint:ℝ)/valueScale :=
  paper_endpoint_bound hc ht hN (Nat.floor_le (Real.exp_pos _).le)

end
end Section4Integration.PaperEndpoint

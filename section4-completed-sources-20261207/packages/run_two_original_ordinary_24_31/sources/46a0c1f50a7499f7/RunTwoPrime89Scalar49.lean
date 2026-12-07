import Section4Integration.RunTwoTwentyTwoBlockSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Section4Integration.RunTwoPrime89Scalar49
open Section4 ChenSections LowerArithmetic LowerOrdinaryProof LowerRowProof Manuscript
open OrdinaryCorrections OrdinaryProgressions FirstCellPrimePowerNumerics
open FirstCellSquareHead FirstCellEarlyMiddle RunTwoTwentyTwoRows
open RunTwoTwentyTwoRegularRows RunTwoTwentyTwoBlockChoice RunTwoTwentyTwoBlockSource RunOneEarlyVerifier
open scoped BigOperators Classical
noncomputable section

private def selectedRow : Row := ⟨33/8,207/16,7,22,1,false,0⟩
private theorem selected_valid : RunTwoTwentyTwoRows.validBlocks selectedRow = true := by decide +kernel
private theorem selected_density : blockDensity
    (RunTwoTwentyTwoRows.tailBlock selectedRow.k selectedRow.m) < 1 := by decide +kernel
private def checkedFee : FeeBounds := ⟨10063914263/10000000000,270270071/10000000000000,38639447/20000000000000⟩
private theorem checked_fees : RunTwoTwentyTwoRows.FeesValid (47) selectedRow checkedFee := by
  apply RunTwoTwentyTwoDirectedBounds.fees_sound (den := 16066463113)
  decide +kernel

theorem restoration_le {N : ℕ} (hlo : (43:ℝ) ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 49) :
    (22*(Real.log (N:ℝ)/4)) / normalizingMass true N cutoff ≤ 1/1000000000000 := by
  have hN := Section4.nat_pos_of_log_ge_43 hlo
  have hmpos := normalizingMass_pos true hN cutoff
  have hm := RunTwoTwentyTwoRegularRows.mass_lower N
  have hn := FirstCellEarlyMiddle.large_N hlo
  apply (div_le_iff₀ hmpos).mpr
  nlinarith only [hm,hn,hhi]

private theorem normalized_le_of_checked_fees {q : ℕ} {logCap : ℚ} {units : ℕ}
    (hq : q.Prime) (hl : (71/16:ℝ) < Real.log (q:ℝ))
    (hu : Real.log (q:ℝ) ≤ (logCap:ℝ)) (hc : (logCap:ℝ) ≤ 13)
    (hunits : RunTwoTwentyTwoBlockChoice.primeUnits logCap checkedFee q ≤ units)
    {N : ℕ} (hlo : (47:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 49) :
    siftedA true N cutoff q / normalizingMass true N cutoff ≤
      (units:ℝ)/10^12 + 1/1000000000000 := by
  have hqz : cutoff < (q:ℝ) :=
    (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hq.pos)).mp hl
  have hw := RunTwoTwentyTwoBlockSource.adjusted_le_rowWeight
    checked_fees selected_valid selected_density (by norm_num)
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hlo) hhi hq hqz (hu.trans hc)
  have hf := RunTwoTwentyTwoBlockChoice.rowWeight_le_units checked_fees logCap hq hu
  have hu' : (RunTwoTwentyTwoBlockChoice.primeUnits logCap checkedFee q:ℝ) ≤ (units:ℝ) := by exact_mod_cast hunits
  have hr := restoration_le (by linarith) hhi
  have hid : siftedA true N cutoff q / normalizingMass true N cutoff =
      adjusted N q + (22*(Real.log (N:ℝ)/4))/normalizingMass true N cutoff := by
    dsimp only [adjusted]
    rw [sub_div]
    ring
  rw [hid]
  linarith only [hw,hf,hu',hr]

private def logCap89 : ℚ := 1122159093/250000000
private theorem log89_enclosure : (71/16:ℝ) < Real.log (89:ℝ) ∧
    Real.log (89:ℝ) ≤ (logCap89:ℝ) := by
  have h := (Bound.logarithm (89:ℚ)).sound (by decide +kernel)
  have hl : (71/16:ℚ) < (Bound.logarithm (89:ℚ)).lo := by decide +kernel
  have hu : (Bound.logarithm (89:ℚ)).hi ≤ logCap89 := by
    unfold logCap89
    decide +kernel
  have hl' : (71/16:ℝ) < ((Bound.logarithm (89:ℚ)).lo:ℝ) := by
    have hc := Rat.cast_lt (K := ℝ) |>.mpr hl
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hc
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hc
  have hu' : ((Bound.logarithm (89:ℚ)).hi:ℝ) ≤ (logCap89:ℝ) := by exact_mod_cast hu
  norm_num only [Rat.cast_ofNat] at h
  exact ⟨hl'.trans_le h.1,h.2.trans hu'⟩

/-- Full actual q=89 debit with the genuine 22-prime cutoff, restoration included. -/
theorem prime89_le {N : ℕ}
    (hlo : (47:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 49) :
    siftedA true N cutoff 89 / normalizingMass true N cutoff ≤
      (11471966/1000000000:ℝ) := by
  have h := normalized_le_of_checked_fees (units := 11471965137)
    (by decide +kernel : Nat.Prime 89) log89_enclosure.1 log89_enclosure.2
    (by norm_num [logCap89]) (by decide +kernel) hlo hhi
  exact h.trans (by norm_num)
end
end Section4Integration.RunTwoPrime89Scalar49


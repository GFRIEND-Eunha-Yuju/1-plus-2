import Section4Integration.RunTwoTwentyThreeBlockSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Section4Integration.RunTwoPrime101Scalar49
open Section4 ChenSections LowerArithmetic LowerOrdinaryProof LowerRowProof Manuscript
open OrdinaryCorrections OrdinaryProgressions FirstCellPrimePowerNumerics
open FirstCellSquareHead FirstCellEarlyMiddle RunTwoTwentyThreeRows
open RunTwoTwentyThreeRegularRows RunTwoTwentyThreeBlockChoice RunTwoTwentyThreeBlockSource RunOneEarlyVerifier
open scoped BigOperators Classical
noncomputable section

private def selectedRow : Row := ⟨33/8,207/16,8,23,1,false,0⟩
private theorem selected_valid : RunTwoTwentyThreeRows.validBlocks selectedRow = true := by decide +kernel
private theorem selected_density : blockDensity
    (RunTwoTwentyThreeRows.tailBlock selectedRow.k selectedRow.m) < 1 := by decide +kernel
private def checkedFee : FeeBounds := ⟨10045352299/10000000000,791265413/25000000000000,100728243/50000000000000⟩
private theorem checked_fees : RunTwoTwentyThreeRows.FeesValid (193/4) selectedRow checkedFee := by
  apply RunTwoTwentyThreeDirectedBounds.fees_sound (den := 30016104762)
  decide +kernel

theorem restoration_le {N : ℕ} (hlo : (43:ℝ) ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 49) :
    (23*(Real.log (N:ℝ)/4)) / normalizingMass true N cutoff ≤ 1/1000000000000 := by
  have hN := Section4.nat_pos_of_log_ge_43 hlo
  have hmpos := normalizingMass_pos true hN cutoff
  have hm := RunTwoTwentyThreeRegularRows.mass_lower N
  have hn := FirstCellEarlyMiddle.large_N hlo
  apply (div_le_iff₀ hmpos).mpr
  nlinarith only [hm,hn,hhi]

private theorem normalized_le_of_checked_fees {q : ℕ} {logCap : ℚ} {units : ℕ}
    (hq : q.Prime) (hl : (72/16:ℝ) < Real.log (q:ℝ))
    (hu : Real.log (q:ℝ) ≤ (logCap:ℝ)) (hc : (logCap:ℝ) ≤ 13)
    (hunits : RunTwoTwentyThreeBlockChoice.primeUnits logCap checkedFee q ≤ units)
    {N : ℕ} (hlo : (193/4:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 49) :
    siftedA true N cutoff q / normalizingMass true N cutoff ≤
      (units:ℝ)/10^12 + 1/1000000000000 := by
  have hqz : cutoff < (q:ℝ) :=
    (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hq.pos)).mp hl
  have hw := RunTwoTwentyThreeBlockSource.adjusted_le_rowWeight
    checked_fees selected_valid selected_density (by norm_num)
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hlo) hhi hq hqz (hu.trans hc)
  have hf := RunTwoTwentyThreeBlockChoice.rowWeight_le_units checked_fees logCap hq hu
  have hu' : (RunTwoTwentyThreeBlockChoice.primeUnits logCap checkedFee q:ℝ) ≤ (units:ℝ) := by exact_mod_cast hunits
  have hr := restoration_le (by linarith) hhi
  have hid : siftedA true N cutoff q / normalizingMass true N cutoff =
      adjusted N q + (23*(Real.log (N:ℝ)/4))/normalizingMass true N cutoff := by
    dsimp only [adjusted]
    rw [sub_div]
    ring
  rw [hid]
  linarith only [hw,hf,hu',hr]

private def logCap101 : ℚ := 4615120519/1000000000
private theorem log101_enclosure : (72/16:ℝ) < Real.log (101:ℝ) ∧
    Real.log (101:ℝ) ≤ (logCap101:ℝ) := by
  have h := (Bound.logarithm (101:ℚ)).sound (by decide +kernel)
  have hl : (72/16:ℚ) < (Bound.logarithm (101:ℚ)).lo := by decide +kernel
  have hu : (Bound.logarithm (101:ℚ)).hi ≤ logCap101 := by
    unfold logCap101
    decide +kernel
  have hl' : (72/16:ℝ) < ((Bound.logarithm (101:ℚ)).lo:ℝ) := by
    have hc := Rat.cast_lt (K := ℝ) |>.mpr hl
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hc
    convert hc using 1; norm_num
  have hu' : ((Bound.logarithm (101:ℚ)).hi:ℝ) ≤ (logCap101:ℝ) := by exact_mod_cast hu
  norm_num only [Rat.cast_ofNat] at h
  exact ⟨hl'.trans_le h.1,h.2.trans hu'⟩

/-- Full actual q=101 debit with the genuine 23-prime cutoff, restoration included. -/
theorem prime101_le {N : ℕ}
    (hlo : (193/4:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 49) :
    siftedA true N cutoff 101 / normalizingMass true N cutoff ≤
      (10086301/1000000000:ℝ) := by
  have h := normalized_le_of_checked_fees (units := 10086300376)
    (by decide +kernel : Nat.Prime 101) log101_enclosure.1 log101_enclosure.2
    (by norm_num [logCap101]) (by decide +kernel) hlo hhi
  exact h.trans (by norm_num)
end
end Section4Integration.RunTwoPrime101Scalar49


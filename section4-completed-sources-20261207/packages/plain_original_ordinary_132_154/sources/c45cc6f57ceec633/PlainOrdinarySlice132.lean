import Section4.PlainMiddleScaledCertificate
import Section4.PlainCorrections60

/-! A uniform bound for the actual ordinary source, not only its sifted main
term. The complete middle, ALL squares and unit/proper-prime-power deletion
are retained. Original-source wrappers must also bind the cell parameters. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
namespace Section4.PlainOrdinaryScaled1792
open scoped BigOperators Classical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open OrdinaryLowerParametric OrdinaryLowerNumerical
noncomputable section

/-- No numeric, AP, character or GRH premise. The checked analytic dependency
is inherited as a proved bridge, not replayed here. -/
theorem ordinary_lower_strict {N : ℕ} (he : Even N)
    (hlo : 7599/128 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    (112/625:ℝ) < ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (165/8)) /
      normalizingMass true N (Real.exp (11/2)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (11/2))
  have hl := PlainSifted44.normalized_sifted_lower_9993 N (by linarith) hhi
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (11/2)) (Real.exp (165/8))) hm.le
  rw [sub_div, rawScore_eq_siftedA true he, sub_div, sub_div] at hb
  have hmid := PlainMiddleScaledCertificate.source_middle_lt hlo hhi
  have hc := PlainCorrections60.all_square_deletion_lt he (by linarith) hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (11/2))
      (fun q => (q:ℝ) ≤ Real.exp (165/8)), siftedA true N (Real.exp (11/2)) q) / 2 /
      normalizingMass true N (Real.exp (11/2)) < (8162:ℝ)/10000 at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (11/2)) (fun _ => True),
      siftedA true N (Real.exp (11/2)) (q*q)) / normalizingMass true N (Real.exp (11/2)) +
      deletionLoss true N / normalizingMass true N (Real.exp (11/2)) < (39:ℝ)/10000 at hc
  linarith


end
end Section4.PlainOrdinaryScaled1792

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Section4.PlainOrdinarySlice132
open Strategy
noncomputable section

/-- Fixed, decidable source parameters and the already proved numerical bound.
This is not an AP, GRH, character-fee or free analytic-budget premise. -/
def InDomain (c : Cell) : Prop :=
  quadraticCell c = true ∧
  (paperStrategy c).stepNum = 1 ∧ (paperStrategy c).stepDen = 8 ∧
  (paperStrategy c).zIndex = 44 ∧ (paperStrategy c).yIndex = 165 ∧
  15198 ≤ c.lo ∧ c.hi ≤ 15360 ∧ c.ordinary ≤ 179200000

/-- One common lower theorem consumes the fixed domain, rather than rerunning
or copying the sieve/character/middle/correction argument for every cell. -/
theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  obtain ⟨hquad, hnum, hden, hz, hy, hl, hu, hm⟩ := hc
  have hlo : (7599/128 : ℝ) ≤ Real.log (N:ℝ) := by
    have hn : (15198 : ℝ) ≤ c.lo := by exact_mod_cast hl
    have hx := hcell.1
    change (c.lo : ℝ) ≤ 256 * Real.log (N:ℝ) at hx
    linarith
  have hhi : Real.log (N:ℝ) ≤ (60 : ℝ) := by
    have hn : (c.hi : ℝ) ≤ 15360 := by exact_mod_cast hu
    have hx := hcell.2
    change 256 * Real.log (N:ℝ) ≤ (c.hi : ℝ) at hx
    linarith
  have hz' : paperZ c = Real.exp (11/2) := by
    simp [paperZ, SourceStrategy.z, SourceStrategy.step, hnum, hden, hz]
    <;> norm_num
  have hy' : paperY c = Real.exp (165/8) := by
    simp [paperY, SourceStrategy.y, SourceStrategy.step, hnum, hden, hy]
    <;> norm_num
  rw [hquad, hz', hy']
  have hmR : (c.ordinary : ℝ) ≤ 179200000 := by exact_mod_cast hm
  have hmain := PlainOrdinaryScaled1792.ordinary_lower_strict he hlo hhi
  change (c.ordinary : ℝ) / 1000000000 ≤ _
  linarith

/-- Full six-field original source cells, not just their printed endpoints. -/
def newCells : List Cell := [
  ⟨15198, 15199, 176457434, 167560255, 8737672, 1⟩,
  ⟨15199, 15200, 176540610, 167643736, 8725969, 1⟩,
  ⟨15200, 15201, 176623694, 167744883, 8714293, 1⟩,
  ⟨15201, 15202, 176706729, 167825459, 8706496, 1⟩,
  ⟨15202, 15203, 176789770, 167908982, 8694822, 1⟩,
  ⟨15203, 15204, 176872676, 167992519, 8683176, 1⟩,
  ⟨15204, 15205, 176955429, 168076062, 8671557, 1⟩,
  ⟨15205, 15206, 177038020, 168176671, 8659966, 1⟩,
  ⟨15206, 15207, 177120487, 168260260, 8648390, 1⟩,
  ⟨15207, 15208, 177203077, 168329477, 8646049, 1⟩,
  ⟨15208, 15209, 177285565, 168413063, 8634478, 1⟩,
  ⟨15209, 15210, 177367892, 168496656, 8622934, 1⟩,
  ⟨15210, 15211, 177450201, 168597853, 8611419, 1⟩,
  ⟨15211, 15212, 177532393, 168681517, 8599924, 1⟩,
  ⟨15212, 15213, 177614460, 168765142, 8588445, 1⟩,
  ⟨15213, 15214, 177696509, 168848788, 8576995, 1⟩,
  ⟨15214, 15215, 177778559, 168929528, 8569419, 1⟩,
  ⟨15215, 15216, 177860613, 169013182, 8557987, 1⟩,
  ⟨15216, 15217, 177942525, 169113941, 8546581, 1⟩,
  ⟨15217, 15218, 178024334, 169185406, 8540437, 1⟩,
  ⟨15218, 15219, 178106094, 169090007, 8704255, 1⟩,
  ⟨15219, 15220, 178187747, 169173538, 8692641, 1⟩,
  ⟨15220, 15221, 178269714, 169257074, 8681055, 1⟩]

theorem new_cells_exact : newCells = (paperCells.drop 132).take 23 := by
  decide +kernel

theorem new_cells_length : newCells.length = 23 := by decide +kernel

/-- Closed finite check against actual paperStrategy and all six source fields. -/
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  unfold InDomain
  decide +kernel

/-- The only premises on N are evenness and membership in the original cell.
In particular there is no free numerical budget or chosen-selector premise. -/
theorem paper_slice_ordinary_lower (c : Cell)
    (hc : c ∈ (paperCells.drop 132).take 23)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  apply source_ordinary_lower c _ N he hcell
  apply new_cells_in_domain c
  simpa only [new_cells_exact] using hc

end
end Section4.PlainOrdinarySlice132

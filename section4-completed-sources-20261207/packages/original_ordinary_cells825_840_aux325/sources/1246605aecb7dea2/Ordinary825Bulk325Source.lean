import Section4.Ordinary824Aux325Sifted
import Section4.Next824Sqrt61
import Section4.Next825BulkMiddle61
import Section4.Next825BulkCorrections61
import Section4.StrategyResults
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
namespace Section4.Ordinary825Bulk325Source
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy

/-! These exact original cells retain selectors320/321/322, capacities354..356,
all six cell fields and both cutoffs. K325 remains only the already proved
internal siftedA witness. The old Next785Bridge.lowerK is unchanged. -/
def originalCell_825 : Cell := ⟨20984,20992,192492276,181900754,2234449,1⟩
def originalCell_826 : Cell := ⟨20992,21000,187906018,177657735,2130509,1⟩
def originalCell_827 : Cell := ⟨21000,21008,188356859,178147831,2108500,1⟩
def originalCell_828 : Cell := ⟨21008,21016,188808393,178638234,2086799,1⟩
def originalCell_829 : Cell := ⟨21016,21024,189256950,179128927,2065401,1⟩
def originalCell_830 : Cell := ⟨21024,21032,189702058,179627963,2044303,1⟩
def originalCell_831 : Cell := ⟨21032,21040,190143917,180119299,2023501,1⟩
def originalCell_832 : Cell := ⟨21040,21048,190585607,180610946,2002991,1⟩
def originalCell_833 : Cell := ⟨21048,21056,191030025,181102869,1982769,1⟩
def originalCell_834 : Cell := ⟨21056,21064,191474884,181603149,1962830,1⟩
def originalCell_835 : Cell := ⟨21064,21072,191917269,181576353,2107516,1⟩
def originalCell_836 : Cell := ⟨21072,21080,192360981,182067814,2086033,1⟩
def originalCell_837 : Cell := ⟨21080,21088,192801965,182559554,2064822,1⟩
def originalCell_838 : Cell := ⟨21088,21096,188250945,178333141,1968831,1⟩
def originalCell_839 : Cell := ⟨21096,21104,188690785,178821122,1948529,1⟩
def originalCell_840 : Cell := ⟨21104,21112,189129685,179309415,1928511,1⟩

def newCells : List Cell := [originalCell_825,originalCell_826,originalCell_827,originalCell_828,originalCell_829,originalCell_830,originalCell_831,originalCell_832,originalCell_833,originalCell_834,originalCell_835,originalCell_836,originalCell_837,originalCell_838,originalCell_839,originalCell_840]

theorem new_cells_exact : newCells = (paperCells.drop 825).take 16 := by decide +kernel

theorem original_cell_fields_825 :
    quadraticCell originalCell_825 = true ∧
    (paperStrategy originalCell_825).stepNum = 1 ∧
    (paperStrategy originalCell_825).stepDen = 8 ∧
    (paperStrategy originalCell_825).zIndex = 61 ∧
    (paperStrategy originalCell_825).yIndex = 224 := by decide +kernel

/-- Original selector320; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_825 (N k : ℕ) (_hk : 320 ≤ k ∧ k ≤ 320) (he : Even N)
    (hlo : ((2623:ℝ)/32) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((82:ℝ)/1)) :
    (192492276:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (224/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (224/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 224 hN).trans
    (Next825BulkMiddle61.original_cell_middle_825 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (224/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_825 (N : ℕ) (he : Even N) (hcell : InCell originalCell_825 N) :
    (originalCell_825.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_825) N (paperZ originalCell_825) (paperY originalCell_825) /
        normalizingMass (quadraticCell originalCell_825) N (paperZ originalCell_825) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_825
  have hz' : paperZ originalCell_825 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_825 = Real.exp (224/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((2623:ℝ)/32) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (20984:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((82:ℝ)/1) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (20992:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (192492276:ℝ)/1000000000 ≤ _
  exact (original_hbound_825 N 320 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_826 :
    quadraticCell originalCell_826 = true ∧
    (paperStrategy originalCell_826).stepNum = 1 ∧
    (paperStrategy originalCell_826).stepDen = 8 ∧
    (paperStrategy originalCell_826).zIndex = 61 ∧
    (paperStrategy originalCell_826).yIndex = 225 := by decide +kernel

/-- Original selector320; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_826 (N k : ℕ) (_hk : 320 ≤ k ∧ k ≤ 320) (he : Even N)
    (hlo : ((82:ℝ)/1) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((2625:ℝ)/32)) :
    (187906018:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_826 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_826 (N : ℕ) (he : Even N) (hcell : InCell originalCell_826 N) :
    (originalCell_826.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_826) N (paperZ originalCell_826) (paperY originalCell_826) /
        normalizingMass (quadraticCell originalCell_826) N (paperZ originalCell_826) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_826
  have hz' : paperZ originalCell_826 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_826 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((82:ℝ)/1) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (20992:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((2625:ℝ)/32) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21000:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (187906018:ℝ)/1000000000 ≤ _
  exact (original_hbound_826 N 320 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_827 :
    quadraticCell originalCell_827 = true ∧
    (paperStrategy originalCell_827).stepNum = 1 ∧
    (paperStrategy originalCell_827).stepDen = 8 ∧
    (paperStrategy originalCell_827).zIndex = 61 ∧
    (paperStrategy originalCell_827).yIndex = 225 := by decide +kernel

/-- Original selector320; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_827 (N k : ℕ) (_hk : 320 ≤ k ∧ k ≤ 320) (he : Even N)
    (hlo : ((2625:ℝ)/32) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((1313:ℝ)/16)) :
    (188356859:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_827 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_827 (N : ℕ) (he : Even N) (hcell : InCell originalCell_827 N) :
    (originalCell_827.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_827) N (paperZ originalCell_827) (paperY originalCell_827) /
        normalizingMass (quadraticCell originalCell_827) N (paperZ originalCell_827) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_827
  have hz' : paperZ originalCell_827 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_827 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((2625:ℝ)/32) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21000:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((1313:ℝ)/16) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21008:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (188356859:ℝ)/1000000000 ≤ _
  exact (original_hbound_827 N 320 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_828 :
    quadraticCell originalCell_828 = true ∧
    (paperStrategy originalCell_828).stepNum = 1 ∧
    (paperStrategy originalCell_828).stepDen = 8 ∧
    (paperStrategy originalCell_828).zIndex = 61 ∧
    (paperStrategy originalCell_828).yIndex = 225 := by decide +kernel

/-- Original selector320; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_828 (N k : ℕ) (_hk : 320 ≤ k ∧ k ≤ 320) (he : Even N)
    (hlo : ((1313:ℝ)/16) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((2627:ℝ)/32)) :
    (188808393:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_828 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_828 (N : ℕ) (he : Even N) (hcell : InCell originalCell_828 N) :
    (originalCell_828.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_828) N (paperZ originalCell_828) (paperY originalCell_828) /
        normalizingMass (quadraticCell originalCell_828) N (paperZ originalCell_828) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_828
  have hz' : paperZ originalCell_828 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_828 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((1313:ℝ)/16) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21008:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((2627:ℝ)/32) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21016:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (188808393:ℝ)/1000000000 ≤ _
  exact (original_hbound_828 N 320 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_829 :
    quadraticCell originalCell_829 = true ∧
    (paperStrategy originalCell_829).stepNum = 1 ∧
    (paperStrategy originalCell_829).stepDen = 8 ∧
    (paperStrategy originalCell_829).zIndex = 61 ∧
    (paperStrategy originalCell_829).yIndex = 225 := by decide +kernel

/-- Original selector320; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_829 (N k : ℕ) (_hk : 320 ≤ k ∧ k ≤ 320) (he : Even N)
    (hlo : ((2627:ℝ)/32) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((657:ℝ)/8)) :
    (189256950:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_829 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_829 (N : ℕ) (he : Even N) (hcell : InCell originalCell_829 N) :
    (originalCell_829.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_829) N (paperZ originalCell_829) (paperY originalCell_829) /
        normalizingMass (quadraticCell originalCell_829) N (paperZ originalCell_829) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_829
  have hz' : paperZ originalCell_829 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_829 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((2627:ℝ)/32) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21016:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((657:ℝ)/8) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21024:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (189256950:ℝ)/1000000000 ≤ _
  exact (original_hbound_829 N 320 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_830 :
    quadraticCell originalCell_830 = true ∧
    (paperStrategy originalCell_830).stepNum = 1 ∧
    (paperStrategy originalCell_830).stepDen = 8 ∧
    (paperStrategy originalCell_830).zIndex = 61 ∧
    (paperStrategy originalCell_830).yIndex = 225 := by decide +kernel

/-- Original selector321; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_830 (N k : ℕ) (_hk : 321 ≤ k ∧ k ≤ 321) (he : Even N)
    (hlo : ((657:ℝ)/8) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((2629:ℝ)/32)) :
    (189702058:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_830 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_830 (N : ℕ) (he : Even N) (hcell : InCell originalCell_830 N) :
    (originalCell_830.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_830) N (paperZ originalCell_830) (paperY originalCell_830) /
        normalizingMass (quadraticCell originalCell_830) N (paperZ originalCell_830) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_830
  have hz' : paperZ originalCell_830 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_830 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((657:ℝ)/8) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21024:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((2629:ℝ)/32) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21032:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (189702058:ℝ)/1000000000 ≤ _
  exact (original_hbound_830 N 321 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_831 :
    quadraticCell originalCell_831 = true ∧
    (paperStrategy originalCell_831).stepNum = 1 ∧
    (paperStrategy originalCell_831).stepDen = 8 ∧
    (paperStrategy originalCell_831).zIndex = 61 ∧
    (paperStrategy originalCell_831).yIndex = 225 := by decide +kernel

/-- Original selector321; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_831 (N k : ℕ) (_hk : 321 ≤ k ∧ k ≤ 321) (he : Even N)
    (hlo : ((2629:ℝ)/32) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((1315:ℝ)/16)) :
    (190143917:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_831 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_831 (N : ℕ) (he : Even N) (hcell : InCell originalCell_831 N) :
    (originalCell_831.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_831) N (paperZ originalCell_831) (paperY originalCell_831) /
        normalizingMass (quadraticCell originalCell_831) N (paperZ originalCell_831) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_831
  have hz' : paperZ originalCell_831 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_831 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((2629:ℝ)/32) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21032:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((1315:ℝ)/16) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21040:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (190143917:ℝ)/1000000000 ≤ _
  exact (original_hbound_831 N 321 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_832 :
    quadraticCell originalCell_832 = true ∧
    (paperStrategy originalCell_832).stepNum = 1 ∧
    (paperStrategy originalCell_832).stepDen = 8 ∧
    (paperStrategy originalCell_832).zIndex = 61 ∧
    (paperStrategy originalCell_832).yIndex = 225 := by decide +kernel

/-- Original selector321; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_832 (N k : ℕ) (_hk : 321 ≤ k ∧ k ≤ 321) (he : Even N)
    (hlo : ((1315:ℝ)/16) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((2631:ℝ)/32)) :
    (190585607:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_832 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_832 (N : ℕ) (he : Even N) (hcell : InCell originalCell_832 N) :
    (originalCell_832.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_832) N (paperZ originalCell_832) (paperY originalCell_832) /
        normalizingMass (quadraticCell originalCell_832) N (paperZ originalCell_832) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_832
  have hz' : paperZ originalCell_832 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_832 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((1315:ℝ)/16) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21040:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((2631:ℝ)/32) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21048:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (190585607:ℝ)/1000000000 ≤ _
  exact (original_hbound_832 N 321 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_833 :
    quadraticCell originalCell_833 = true ∧
    (paperStrategy originalCell_833).stepNum = 1 ∧
    (paperStrategy originalCell_833).stepDen = 8 ∧
    (paperStrategy originalCell_833).zIndex = 61 ∧
    (paperStrategy originalCell_833).yIndex = 225 := by decide +kernel

/-- Original selector321; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_833 (N k : ℕ) (_hk : 321 ≤ k ∧ k ≤ 321) (he : Even N)
    (hlo : ((2631:ℝ)/32) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((329:ℝ)/4)) :
    (191030025:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_833 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_833 (N : ℕ) (he : Even N) (hcell : InCell originalCell_833 N) :
    (originalCell_833.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_833) N (paperZ originalCell_833) (paperY originalCell_833) /
        normalizingMass (quadraticCell originalCell_833) N (paperZ originalCell_833) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_833
  have hz' : paperZ originalCell_833 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_833 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((2631:ℝ)/32) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21048:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((329:ℝ)/4) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21056:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (191030025:ℝ)/1000000000 ≤ _
  exact (original_hbound_833 N 321 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_834 :
    quadraticCell originalCell_834 = true ∧
    (paperStrategy originalCell_834).stepNum = 1 ∧
    (paperStrategy originalCell_834).stepDen = 8 ∧
    (paperStrategy originalCell_834).zIndex = 61 ∧
    (paperStrategy originalCell_834).yIndex = 225 := by decide +kernel

/-- Original selector321; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_834 (N k : ℕ) (_hk : 321 ≤ k ∧ k ≤ 321) (he : Even N)
    (hlo : ((329:ℝ)/4) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((2633:ℝ)/32)) :
    (191474884:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_834 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_834 (N : ℕ) (he : Even N) (hcell : InCell originalCell_834 N) :
    (originalCell_834.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_834) N (paperZ originalCell_834) (paperY originalCell_834) /
        normalizingMass (quadraticCell originalCell_834) N (paperZ originalCell_834) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_834
  have hz' : paperZ originalCell_834 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_834 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((329:ℝ)/4) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21056:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((2633:ℝ)/32) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21064:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (191474884:ℝ)/1000000000 ≤ _
  exact (original_hbound_834 N 321 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_835 :
    quadraticCell originalCell_835 = true ∧
    (paperStrategy originalCell_835).stepNum = 1 ∧
    (paperStrategy originalCell_835).stepDen = 8 ∧
    (paperStrategy originalCell_835).zIndex = 61 ∧
    (paperStrategy originalCell_835).yIndex = 225 := by decide +kernel

/-- Original selector321; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_835 (N k : ℕ) (_hk : 321 ≤ k ∧ k ≤ 321) (he : Even N)
    (hlo : ((2633:ℝ)/32) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((1317:ℝ)/16)) :
    (191917269:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_835 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_835 (N : ℕ) (he : Even N) (hcell : InCell originalCell_835 N) :
    (originalCell_835.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_835) N (paperZ originalCell_835) (paperY originalCell_835) /
        normalizingMass (quadraticCell originalCell_835) N (paperZ originalCell_835) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_835
  have hz' : paperZ originalCell_835 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_835 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((2633:ℝ)/32) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21064:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((1317:ℝ)/16) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21072:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (191917269:ℝ)/1000000000 ≤ _
  exact (original_hbound_835 N 321 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_836 :
    quadraticCell originalCell_836 = true ∧
    (paperStrategy originalCell_836).stepNum = 1 ∧
    (paperStrategy originalCell_836).stepDen = 8 ∧
    (paperStrategy originalCell_836).zIndex = 61 ∧
    (paperStrategy originalCell_836).yIndex = 225 := by decide +kernel

/-- Original selector321; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_836 (N k : ℕ) (_hk : 321 ≤ k ∧ k ≤ 321) (he : Even N)
    (hlo : ((1317:ℝ)/16) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((2635:ℝ)/32)) :
    (192360981:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_836 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_836 (N : ℕ) (he : Even N) (hcell : InCell originalCell_836 N) :
    (originalCell_836.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_836) N (paperZ originalCell_836) (paperY originalCell_836) /
        normalizingMass (quadraticCell originalCell_836) N (paperZ originalCell_836) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_836
  have hz' : paperZ originalCell_836 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_836 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((1317:ℝ)/16) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21072:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((2635:ℝ)/32) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21080:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (192360981:ℝ)/1000000000 ≤ _
  exact (original_hbound_836 N 321 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_837 :
    quadraticCell originalCell_837 = true ∧
    (paperStrategy originalCell_837).stepNum = 1 ∧
    (paperStrategy originalCell_837).stepDen = 8 ∧
    (paperStrategy originalCell_837).zIndex = 61 ∧
    (paperStrategy originalCell_837).yIndex = 225 := by decide +kernel

/-- Original selector321; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_837 (N k : ℕ) (_hk : 321 ≤ k ∧ k ≤ 321) (he : Even N)
    (hlo : ((2635:ℝ)/32) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((659:ℝ)/8)) :
    (192801965:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (225/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (225/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 225 hN).trans
    (Next825BulkMiddle61.original_cell_middle_837 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (225/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_837 (N : ℕ) (he : Even N) (hcell : InCell originalCell_837 N) :
    (originalCell_837.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_837) N (paperZ originalCell_837) (paperY originalCell_837) /
        normalizingMass (quadraticCell originalCell_837) N (paperZ originalCell_837) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_837
  have hz' : paperZ originalCell_837 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_837 = Real.exp (225/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((2635:ℝ)/32) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21080:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((659:ℝ)/8) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21088:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (192801965:ℝ)/1000000000 ≤ _
  exact (original_hbound_837 N 321 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_838 :
    quadraticCell originalCell_838 = true ∧
    (paperStrategy originalCell_838).stepNum = 1 ∧
    (paperStrategy originalCell_838).stepDen = 8 ∧
    (paperStrategy originalCell_838).zIndex = 61 ∧
    (paperStrategy originalCell_838).yIndex = 226 := by decide +kernel

/-- Original selector322; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_838 (N k : ℕ) (_hk : 322 ≤ k ∧ k ≤ 322) (he : Even N)
    (hlo : ((659:ℝ)/8) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((2637:ℝ)/32)) :
    (188250945:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (226/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (226/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 226 hN).trans
    (Next825BulkMiddle61.original_cell_middle_838 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (226/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_838 (N : ℕ) (he : Even N) (hcell : InCell originalCell_838 N) :
    (originalCell_838.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_838) N (paperZ originalCell_838) (paperY originalCell_838) /
        normalizingMass (quadraticCell originalCell_838) N (paperZ originalCell_838) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_838
  have hz' : paperZ originalCell_838 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_838 = Real.exp (226/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((659:ℝ)/8) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21088:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((2637:ℝ)/32) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21096:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (188250945:ℝ)/1000000000 ≤ _
  exact (original_hbound_838 N 322 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_839 :
    quadraticCell originalCell_839 = true ∧
    (paperStrategy originalCell_839).stepNum = 1 ∧
    (paperStrategy originalCell_839).stepDen = 8 ∧
    (paperStrategy originalCell_839).zIndex = 61 ∧
    (paperStrategy originalCell_839).yIndex = 226 := by decide +kernel

/-- Original selector322; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_839 (N k : ℕ) (_hk : 322 ≤ k ∧ k ≤ 322) (he : Even N)
    (hlo : ((2637:ℝ)/32) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((1319:ℝ)/16)) :
    (188690785:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (226/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (226/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 226 hN).trans
    (Next825BulkMiddle61.original_cell_middle_839 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (226/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_839 (N : ℕ) (he : Even N) (hcell : InCell originalCell_839 N) :
    (originalCell_839.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_839) N (paperZ originalCell_839) (paperY originalCell_839) /
        normalizingMass (quadraticCell originalCell_839) N (paperZ originalCell_839) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_839
  have hz' : paperZ originalCell_839 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_839 = Real.exp (226/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((2637:ℝ)/32) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21096:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((1319:ℝ)/16) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21104:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (188690785:ℝ)/1000000000 ≤ _
  exact (original_hbound_839 N 322 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

theorem original_cell_fields_840 :
    quadraticCell originalCell_840 = true ∧
    (paperStrategy originalCell_840).stepNum = 1 ∧
    (paperStrategy originalCell_840).stepDen = 8 ∧
    (paperStrategy originalCell_840).zIndex = 61 ∧
    (paperStrategy originalCell_840).yIndex = 226 := by decide +kernel

/-- Original selector322; internal witness325 is already sealed in the sifted theorem. -/
theorem original_hbound_840 (N k : ℕ) (_hk : 322 ≤ k ∧ k ≤ 322) (he : Even N)
    (hlo : ((1319:ℝ)/16) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ ((2639:ℝ)/32)) :
    (189129685:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (61/8)) (Real.exp (226/8)) /
        normalizingMass true N (Real.exp (61/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (61/8))
  have hs := Next824Sqrt61.sqrt_lower (N:=N) (by linarith)
  have hl := Ordinary824Aux325Sifted.normalized_sifted_lower N (by linarith) (by linarith) hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (61/8)) (Real.exp (226/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 61 226 hN).trans
    (Next825BulkMiddle61.original_cell_middle_840 hlo hhi)
  have hc := Next825BulkCorrections61.all_square_deletion_lt he (by linarith) (by linarith)
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8))
      (fun q => (q:ℝ) ≤ Real.exp (226/8)), siftedA true N (Real.exp (61/8)) q) / 2 /
      normalizingMass true N (Real.exp (61/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (61/8)) (fun _ => True),
      siftedA true N (Real.exp (61/8)) (q*q)) / normalizingMass true N (Real.exp (61/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (61/8)) < ((15030901:ℝ)/5000000000) at hc
  norm_num only [one_div] at hc
  linarith

theorem original_ordinary_lower_840 (N : ℕ) (he : Even N) (hcell : InCell originalCell_840 N) :
    (originalCell_840.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell_840) N (paperZ originalCell_840) (paperY originalCell_840) /
        normalizingMass (quadraticCell originalCell_840) N (paperZ originalCell_840) := by
  obtain ⟨hq,hn,hd,hz,hy⟩ := original_cell_fields_840
  have hz' : paperZ originalCell_840 = Real.exp (61/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hn,hd,hz] <;> ring_nf
  have hy' : paperY originalCell_840 = Real.exp (226/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hn,hd,hy] <;> ring_nf
  have hlo : ((1319:ℝ)/16) ≤ Real.log (N:ℝ) := by
    have h := hcell.1
    change (21104:ℝ) ≤ 256*Real.log (N:ℝ) at h
    linarith
  have hhi : Real.log (N:ℝ) ≤ ((2639:ℝ)/32) := by
    have h := hcell.2
    change 256*Real.log (N:ℝ) ≤ (21112:ℝ) at h
    linarith
  rw [hq,hz',hy']
  change (189129685:ℝ)/1000000000 ≤ _
  exact (original_hbound_840 N 322 ⟨le_rfl,le_rfl⟩ he hlo hhi).le

/-- Exact original source API for16 unchanged cells. Requires fresh compilation,
independent kernel replay and raw/private closure acceptance before integration. -/
theorem paper_slice_ordinary_lower (c : Cell) (hc : c ∈ (paperCells.drop 825).take 16)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  have hx : c ∈ newCells := by simpa only [new_cells_exact] using hc
  simp only [newCells, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h825 | h826 | h827 | h828 | h829 | h830 | h831 | h832 | h833 | h834 | h835 | h836 | h837 | h838 | h839 | h840
  · subst c
    exact original_ordinary_lower_825 N he hcell
  · subst c
    exact original_ordinary_lower_826 N he hcell
  · subst c
    exact original_ordinary_lower_827 N he hcell
  · subst c
    exact original_ordinary_lower_828 N he hcell
  · subst c
    exact original_ordinary_lower_829 N he hcell
  · subst c
    exact original_ordinary_lower_830 N he hcell
  · subst c
    exact original_ordinary_lower_831 N he hcell
  · subst c
    exact original_ordinary_lower_832 N he hcell
  · subst c
    exact original_ordinary_lower_833 N he hcell
  · subst c
    exact original_ordinary_lower_834 N he hcell
  · subst c
    exact original_ordinary_lower_835 N he hcell
  · subst c
    exact original_ordinary_lower_836 N he hcell
  · subst c
    exact original_ordinary_lower_837 N he hcell
  · subst c
    exact original_ordinary_lower_838 N he hcell
  · subst c
    exact original_ordinary_lower_839 N he hcell
  · subst c
    exact original_ordinary_lower_840 N he hcell

end
end Section4.Ordinary825Bulk325Source

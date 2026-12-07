import Section4.PlainTop45Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainOrdinarySlice243
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational PlainMiddleWindows45 PlainMiddleSource45
open PlainMiddleScaled45 PlainRows45Values PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy
/-- Original source fields plus a union of verified common numerical domains. -/
def InDomain (c : Cell) : Prop :=
  quadraticCell c = true ∧
  (paperStrategy c).stepNum = 1 ∧ (paperStrategy c).stepDen = 8 ∧
  (paperStrategy c).zIndex = 45 ∧ c.hi ≤ 15616 ∧
  (((paperStrategy c).yIndex = 167 ∧ 15402 ≤ c.lo ∧ c.ordinary ≤ 180464517) ∨
   ((paperStrategy c).yIndex = 168 ∧ 15406 ≤ c.lo ∧ c.ordinary ≤ 174004956) ∨
   ((paperStrategy c).yIndex = 168 ∧ 15456 ≤ c.lo ∧ c.ordinary ≤ 177475578) ∨
   ((paperStrategy c).yIndex = 169 ∧ 15496 ≤ c.lo ∧ c.ordinary ≤ 173339466) ∨
   ((paperStrategy c).yIndex = 169 ∧ 15536 ≤ c.lo ∧ c.ordinary ≤ 175744334) ∨
   ((paperStrategy c).yIndex = 169 ∧ 15568 ≤ c.lo ∧ c.ordinary ≤ 177523964) ∨
   ((paperStrategy c).yIndex = 170 ∧ 15592 ≤ c.lo ∧ c.ordinary ≤ 172200655) ∨
   ((paperStrategy c).yIndex = 170 ∧ 15608 ≤ c.lo ∧ c.ordinary ≤ 173029387))

theorem source_ordinary_lower (c : Cell) (hc : InDomain c)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  obtain ⟨hquad,hnum,hden,hz,hu,hbands⟩ := hc
  have hhi : Real.log (N:ℝ) ≤ (61:ℝ) := by
    have hn : (c.hi:ℝ) ≤ 15616 := by exact_mod_cast hu
    have hx := hcell.2
    change 256*Real.log (N:ℝ) ≤ (c.hi:ℝ) at hx
    linarith
  have hz' : paperZ c = Real.exp (45/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hnum,hden,hz] <;> norm_num
  rw [hquad,hz']
  change (c.ordinary:ℝ)/1000000000 ≤ _
  rcases hbands with hb | hb | hb | hb | hb | hb | hb | hb
  · have hy' : paperY c = Real.exp (167/8) := by
      simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hb.1] <;> norm_num
    rw [hy']
    have hlo : (15402/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15402:ℝ) ≤ c.lo := by exact_mod_cast hb.2.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 180464517 := by exact_mod_cast hb.2.2
    have h := PlainTop45Bands.ordinary_lower_band0 he hlo hhi
    linarith
  · have hy' : paperY c = Real.exp (168/8) := by
      simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hb.1] <;> norm_num
    rw [hy']
    have hlo : (15406/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15406:ℝ) ≤ c.lo := by exact_mod_cast hb.2.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 174004956 := by exact_mod_cast hb.2.2
    have h := PlainTop45Bands.ordinary_lower_band1 he hlo hhi
    linarith
  · have hy' : paperY c = Real.exp (168/8) := by
      simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hb.1] <;> norm_num
    rw [hy']
    have hlo : (15456/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15456:ℝ) ≤ c.lo := by exact_mod_cast hb.2.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 177475578 := by exact_mod_cast hb.2.2
    have h := PlainTop45Bands.ordinary_lower_band2 he hlo hhi
    linarith
  · have hy' : paperY c = Real.exp (169/8) := by
      simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hb.1] <;> norm_num
    rw [hy']
    have hlo : (15496/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15496:ℝ) ≤ c.lo := by exact_mod_cast hb.2.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 173339466 := by exact_mod_cast hb.2.2
    have h := PlainTop45Bands.ordinary_lower_band3 he hlo hhi
    linarith
  · have hy' : paperY c = Real.exp (169/8) := by
      simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hb.1] <;> norm_num
    rw [hy']
    have hlo : (15536/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15536:ℝ) ≤ c.lo := by exact_mod_cast hb.2.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 175744334 := by exact_mod_cast hb.2.2
    have h := PlainTop45Bands.ordinary_lower_band4 he hlo hhi
    linarith
  · have hy' : paperY c = Real.exp (169/8) := by
      simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hb.1] <;> norm_num
    rw [hy']
    have hlo : (15568/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15568:ℝ) ≤ c.lo := by exact_mod_cast hb.2.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 177523964 := by exact_mod_cast hb.2.2
    have h := PlainTop45Bands.ordinary_lower_band5 he hlo hhi
    linarith
  · have hy' : paperY c = Real.exp (170/8) := by
      simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hb.1] <;> norm_num
    rw [hy']
    have hlo : (15592/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15592:ℝ) ≤ c.lo := by exact_mod_cast hb.2.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 172200655 := by exact_mod_cast hb.2.2
    have h := PlainTop45Bands.ordinary_lower_band6 he hlo hhi
    linarith
  · have hy' : paperY c = Real.exp (170/8) := by
      simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hb.1] <;> norm_num
    rw [hy']
    have hlo : (15608/256:ℝ) ≤ Real.log (N:ℝ) := by
      have hn : (15608:ℝ) ≤ c.lo := by exact_mod_cast hb.2.1
      have hx := hcell.1
      change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
      linarith
    have hm : (c.ordinary:ℝ) ≤ 173029387 := by exact_mod_cast hb.2.2
    have h := PlainTop45Bands.ordinary_lower_band7 he hlo hhi
    linarith

def newCells : List Cell := [
  ⟨15402, 15404, 177107554, 166982316, 9013296, 1⟩,
  ⟨15404, 15406, 177272609, 167146198, 8990542, 1⟩,
  ⟨15406, 15408, 170125546, 160796262, 8504574, 1⟩,
  ⟨15408, 15410, 170294879, 160973652, 8482665, 1⟩,
  ⟨15410, 15412, 170463789, 161124281, 8466179, 1⟩,
  ⟨15412, 15414, 170632511, 161302172, 8444986, 1⟩,
  ⟨15414, 15416, 170801115, 161464046, 8423153, 1⟩,
  ⟨15416, 15418, 170969547, 161625856, 8401431, 1⟩,
  ⟨15418, 15420, 171137513, 161801730, 8381959, 1⟩,
  ⟨15420, 15422, 171305619, 161954211, 8364201, 1⟩,
  ⟨15422, 15424, 171473461, 162116130, 8342680, 1⟩,
  ⟨15424, 15432, 171640746, 162946388, 8359503, 1⟩,
  ⟨15432, 15440, 172307197, 163135710, 8809296, 1⟩,
  ⟨15440, 15448, 172970741, 163804922, 8724409, 1⟩,
  ⟨15448, 15456, 173635335, 164457923, 8640619, 1⟩,
  ⟨15456, 15464, 174300185, 165128387, 8557925, 1⟩,
  ⟨15464, 15472, 174963597, 165781875, 8478193, 1⟩,
  ⟨15472, 15480, 175620151, 166436645, 8517178, 1⟩,
  ⟨15480, 15488, 176272316, 167092132, 8437599, 1⟩,
  ⟨15488, 15496, 176921618, 167686368, 8439757, 1⟩,
  ⟨15496, 15504, 170354934, 161876175, 7921717, 1⟩,
  ⟨15504, 15512, 171013478, 162540752, 7846361, 1⟩,
  ⟨15512, 15520, 171672584, 163665019, 7315733, 1⟩,
  ⟨15520, 15528, 172332702, 164332900, 7247904, 1⟩,
  ⟨15528, 15536, 172993019, 164046902, 8108803, 1⟩,
  ⟨15536, 15544, 173647018, 164721862, 8027381, 1⟩,
  ⟨15544, 15552, 174295629, 165371406, 7950941, 1⟩,
  ⟨15552, 15560, 174940837, 166038007, 7875505, 1⟩,
  ⟨15560, 15568, 175582703, 166677982, 7850628, 1⟩,
  ⟨15568, 15576, 176220126, 167270420, 7850317, 1⟩,
  ⟨15576, 15584, 176857117, 166347992, 9344709, 1⟩,
  ⟨15584, 15592, 177495383, 167009893, 9252488, 1⟩,
  ⟨15592, 15600, 171031241, 161741621, 8162313, 1⟩,
  ⟨15600, 15608, 171682539, 162147046, 8338513, 1⟩,
  ⟨15608, 15616, 172328028, 162787661, 8256683, 1⟩]

theorem new_cells_exact : newCells = (paperCells.drop 243).take 35 := by decide +kernel
theorem new_cells_length : newCells.length = 35 := by decide +kernel
theorem new_cells_in_domain : ∀ c ∈ newCells, InDomain c := by
  unfold InDomain
  decide +kernel
/-- Exact paper source ordinary; no free analytic or numerical budget premise. -/
theorem paper_slice_ordinary_lower (c : Cell)
    (hc : c ∈ (paperCells.drop 243).take 35)
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  apply source_ordinary_lower c _ N he hcell
  apply new_cells_in_domain c
  simpa only [new_cells_exact] using hc

end
end Section4.PlainOrdinarySlice243

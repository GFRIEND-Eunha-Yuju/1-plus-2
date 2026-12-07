import Section4.Next361MiddleWindows
import Section4.StrategyResults
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bridge
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Strategy
/-- Original lower selector, checked against every unchanged source cell. -/
def lowerK (c : Cell) : ℕ :=
  if c.lo < 16736 then 255 else
  if c.lo < 16800 then 256 else
  if c.lo < 16872 then 257 else
  if c.lo < 16936 then 258 else
  if c.lo < 17000 then 259 else
  if c.lo < 17064 then 260 else
  if c.lo < 17136 then 261 else
  if c.lo < 17200 then 262 else
  if c.lo < 17264 then 263 else
  if c.lo < 17344 then 264 else
  if c.lo < 17408 then 265 else
  if c.lo < 17472 then 266 else
  if c.lo < 17536 then 267 else
  if c.lo < 17600 then 268 else
  if c.lo < 17664 then 269 else
  if c.lo < 17728 then 270 else
  if c.lo < 17808 then 271 else
  if c.lo < 17872 then 272 else
  if c.lo < 17936 then 273 else
  if c.lo < 18000 then 274 else
  if c.lo < 18064 then 275 else
  if c.lo < 18160 then 276 else
  if c.lo < 18208 then 277 else
  if c.lo < 18304 then 278 else
  if c.lo < 18352 then 279 else
  if c.lo < 18400 then 280 else
  if c.lo < 18496 then 281 else
  if c.lo < 18544 then 282 else
  if c.lo < 18592 then 283 else
  if c.lo < 18688 then 284 else
  if c.lo < 18752 then 285 else
  if c.lo < 18816 then 286 else
  if c.lo < 18880 then 287 else
  if c.lo < 18944 then 288 else
  289
def InBand (c : Cell) (z y lo hi kl ku cap : ℕ) : Prop :=
  quadraticCell c = true ∧
  (paperStrategy c).stepNum = 1 ∧ (paperStrategy c).stepDen = 8 ∧
  (paperStrategy c).zIndex = z ∧ (paperStrategy c).yIndex = y ∧
  lo ≤ c.lo ∧ c.hi ≤ hi ∧ c.ordinary ≤ cap ∧
  kl ≤ lowerK c ∧ lowerK c ≤ ku

lemma source_of_interval (c : Cell) (z y lo hi kl ku cap : ℕ) (H : ℝ)
    (hh : (hi:ℝ)/256 ≤ H) (hc : InBand c z y lo hi kl ku cap)
    (hbound : ∀ N k : ℕ, kl ≤ k ∧ k ≤ ku → Even N →
      (lo:ℝ)/256 ≤ Real.log (N:ℝ) → Real.log (N:ℝ) ≤ H →
      (cap:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp ((z:ℝ)/8)) (Real.exp ((y:ℝ)/8)) /
        normalizingMass true N (Real.exp ((z:ℝ)/8)))
    (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary : ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  obtain ⟨hquad,hnum,hden,hz,hy,hl,hu,ht,hkl,hku⟩ := hc
  have hlo : (lo:ℝ)/256 ≤ Real.log (N:ℝ) := by
    have hn : (lo:ℝ) ≤ c.lo := by exact_mod_cast hl
    have hx := hcell.1
    change (c.lo:ℝ) ≤ 256*Real.log (N:ℝ) at hx
    linarith
  have hhi : Real.log (N:ℝ) ≤ H := by
    have hn : (c.hi:ℝ) ≤ hi := by exact_mod_cast hu
    have hx := hcell.2
    change 256*Real.log (N:ℝ) ≤ (c.hi:ℝ) at hx
    linarith
  have hz' : paperZ c = Real.exp ((z:ℝ)/8) := by
    simp [paperZ,SourceStrategy.z,SourceStrategy.step,hnum,hden,hz] <;> ring_nf
  have hy' : paperY c = Real.exp ((y:ℝ)/8) := by
    simp [paperY,SourceStrategy.y,SourceStrategy.step,hnum,hden,hy] <;> ring_nf
  rw [hquad,hz',hy']
  change (c.ordinary:ℝ)/1000000000 ≤ _
  have hm : (c.ordinary:ℝ) ≤ cap := by exact_mod_cast ht
  have h := hbound N (lowerK c) ⟨hkl,hku⟩ he hlo hhi
  linarith

end
end Section4.Next431Bridge

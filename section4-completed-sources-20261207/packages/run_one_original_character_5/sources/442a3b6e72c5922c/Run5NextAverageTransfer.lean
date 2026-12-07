import Section4Integration.Run5NextCumulative
import Section4Integration.Run5NextEnvelopeTransfer
import Section4Integration.FirstCellPrimeLogRational

/-! Shared bounds for the actual 80-shift means in original paperCells 3--4. -/
namespace Section4Integration.Run5NextAverageTransfer
open Run5NextParameterBridge Run1SignedEnvelope Run5NextCumulative
open FirstCellSignedCumulativeCertificate (config)
open FirstCellConductorProducts FirstCellPrimeLogRational
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def bUpper (j : Fin 5) : ℚ := slopeCeiling j + Run34Tail.slopeCeiling
def aSlope (j : Fin 5) : ℚ := bUpper j + Run5NextEnvelopeTransfer.deletedUnit
def aOffset (j : Fin 5) : ℚ := offsetCeiling j + 3/5
def aUpper (j : Fin 5) (ds : List ℕ) : ℚ :=
  aSlope j * (ds.map primeLogUpper).sum + aOffset j

def Certificate (j : Fin 5) : Prop :=
  (referenceSlope j).valid = true ∧ (referenceOffset j).valid = true ∧
  (referenceSlope j).hi ≤ slopeCeiling j ∧ (referenceOffset j).hi ≤ offsetCeiling j

theorem constants_nonneg (j : Fin 5) :
    0 ≤ slopeCeiling j ∧ 0 ≤ offsetCeiling j ∧ 0 ≤ bUpper j ∧ 0 ≤ aSlope j := by
  fin_cases j <;> norm_num [slopeCeiling,offsetCeiling,bUpper,aSlope,
    Run34Tail.slopeCeiling,FirstCellSignedTailRational.tailFactorQ,Run5NextEnvelopeTransfer.deletedUnit]

theorem finite_mean_le (f : ℕ → ℝ) (b : ℝ) (hf : ∀ k < 80, f k ≤ b) :
    (1/80:ℝ) * (∑ k ∈ Finset.range 80, f k) ≤ b := by
  calc
    _ ≤ (1/80:ℝ) * (∑ _k ∈ Finset.range 80, b) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k hk => hf k (Finset.mem_range.mp hk)))
        (by norm_num)
    _ = b := by simp

theorem actual_mean_bounds (i : Fin 1) (j : Fin 5) (hc : Certificate j)
    (f : ℕ) (hf : 0 < f) :
    averagedB config (sourceIndex i) j ≤ (bUpper j:ℝ) ∧
    averagedA config f (sourceIndex i) j ≤ (aSlope j:ℝ)*Real.log (f:ℝ)+(aOffset j:ℝ) := by
  have hn := constants_nonneg j
  have hsk : ∀ k < 80,
      narrowB config (sourceIndex i) j k ≤ (bUpper j:ℝ) ∧
      narrowA config f (sourceIndex i) j k ≤ (aSlope j:ℝ)*Real.log (f:ℝ)+(aOffset j:ℝ) := by
    intro k hk
    have hs := (actual_slope_le i j k hk hc.1).trans (Rat.cast_le.mpr hc.2.2.1)
    have ho := (actual_offset_le i j k hk hc.2.1).trans (Rat.cast_le.mpr hc.2.2.2)
    have h := Run5NextEnvelopeTransfer.narrow_bounds i j k hk f hf
      (slopeCeiling j:ℝ) (offsetCeiling j:ℝ)
      (Rat.cast_nonneg.mpr hn.1) (Rat.cast_nonneg.mpr hn.2.1) hs ho
    simpa only [bUpper,aSlope,aOffset,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,add_assoc] using h
  exact ⟨finite_mean_le _ _ (fun k hk => (hsk k hk).1),
    finite_mean_le _ _ (fun k hk => (hsk k hk).2)⟩

theorem actual_aUpper (i : Fin 1) (j : Fin 5) (hc : Certificate j)
    (ds : List ℕ) (hp : Section4.RosserArithmetic.PrimeTable ds)
    (hl : ∀ p ∈ ds, p ∈ primes) :
    averagedA config ds.prod (sourceIndex i) j ≤ (aUpper j ds:ℝ) := by
  have ha := (actual_mean_bounds i j hc ds.prod (prod_pos hp)).2
  have hs : (0:ℝ) ≤ (aSlope j:ℝ) := Rat.cast_nonneg.mpr (constants_nonneg j).2.2.2
  have h := ha.trans (add_le_add (mul_le_mul_of_nonneg_left (log_prod_le ds hl) hs) le_rfl)
  simpa only [aUpper,Rat.cast_add,Rat.cast_mul] using h

end
end Section4Integration.Run5NextAverageTransfer

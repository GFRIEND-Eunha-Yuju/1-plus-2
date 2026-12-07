import Section4Integration.Run1MeanLedger

/-! Exact rational kernels for original Run1 source cells 1 and 2.
The actual q/r variances and shifted averaged envelopes are explicit inputs to
local comparison lemmas, not axioms or a claimed completed character budget.
The pair/square minimum is kept per actual conductor and per actual Q column. -/
namespace Section4Integration.Run1FeeRational
open Real Section4.ConvertedLogMoments Section4.ConvertedMellinSharp
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1FiniteMeans Section4Integration.Run1SignedEnvelope
open Section4Integration.Run1MeanIntegral Section4Integration.Run1MeanLedger
open FirstCellCharacterAverage
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

/-- Each source cell uses its own right endpoint, not the first-cell 345/8. -/
def kernelFactor (i : Fin 2) : ℚ :=
  if i.val = 0 then 1594990679/1617782166 else 3208576075/3254294043

theorem selectedFactor_exact (i : Fin 2) :
    selectedFactor 4 (logRight (sourceIndex i)) = (kernelFactor i:ℝ) := by
  fin_cases i <;>
    norm_num [sourceIndex, logRight, kernelFactor, selectedFactor, sharpFactor,
      baseCorrection, ratioCoefficient, ratioBase,
      Section4.ConvertedMajorant.harmonic, Finset.sum_Icc_succ_top]

def k0 (i : Fin 2) : ℚ := kernelFactor i * (79961/100000) / 2
def k1 (i : Fin 2) : ℚ := kernelFactor i * (160191/100000) / 2
def k2 (i : Fin 2) : ℚ := kernelFactor i * (360801/100000) / 2

def pairKernel (i : Fin 2) (A B : ℚ) : ℚ := k0 i * A + k1 i * B

def squareKernel (i : Fin 2) (A B : ℚ) : ℚ :=
  k0 i * A^2 + 2 * k1 i * A * B + k2 i * B^2

def fee (i : Fin 2) (A B u v : ℚ) : ℚ :=
  min (u * pairKernel i A B) (v * squareKernel i A B)

theorem coefficients_nonneg (i : Fin 2) :
    (0:ℚ) ≤ k0 i ∧ 0 ≤ k1 i ∧ 0 ≤ k2 i := by
  fin_cases i <;> norm_num [k0, k1, k2, kernelFactor]

theorem actual_pair_kernel (i : Fin 2) (d A B : ℝ) :
    2 * selectedFactor 4 (logRight (sourceIndex i)) *
      envelopeCap (d*A/4) (d*B/4) 0 =
        d * ((k0 i:ℝ)*A + (k1 i:ℝ)*B) := by
  rw [selectedFactor_exact]
  norm_num [envelopeCap, momentCap, k0, k1]
  ring

theorem actual_square_kernel (i : Fin 2) (d A B : ℝ) :
    2 * selectedFactor 4 (logRight (sourceIndex i)) *
      envelopeCap (d*A^2/4) (d*(2*A*B)/4) (d*B^2/4) =
        d * ((k0 i:ℝ)*A^2 + 2*(k1 i:ℝ)*A*B + (k2 i:ℝ)*B^2) := by
  rw [selectedFactor_exact]
  norm_num [envelopeCap, momentCap, k0, k1, k2]
  ring

/-- A square-root product bound checked entirely by rational inequalities.
No nonnegativity of the unknown real variances is silently assumed. -/
theorem sqrt_product_le {x y : ℝ} {q r u : ℚ}
    (hx : x ≤ (q:ℝ)) (hy : y ≤ (r:ℝ))
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hu2 : q*r ≤ u^2) :
    Real.sqrt x * Real.sqrt y ≤ (u:ℝ) := by
  calc
    _ ≤ Real.sqrt (q:ℝ) * Real.sqrt (r:ℝ) :=
      mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((q:ℝ)*(r:ℝ)) :=
      (Real.sqrt_mul (by exact_mod_cast hq) _).symm
    _ ≤ (u:ℝ) := (Real.sqrt_le_iff).2
      ⟨by exact_mod_cast hu, by exact_mod_cast hu2⟩

theorem factors_le (N : ℕ) (i : Fin 2) (j : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ Run1OwnedGroups.ownedQ N (sourceIndex i) j) (f : ℕ)
    (q r ρ u v : ℚ)
    (hq : variance (qWindow N (sourceIndex i) j Q hQ) f ≤ (q:ℝ))
    (hr : variance (rWindow N (sourceIndex i) j) f ≤ (r:ℝ))
    (hρ : ((conductorFibre f).card:ℝ) ≤ (ρ:ℝ))
    (hq0 : 0 ≤ q) (hρ0 : 0 ≤ ρ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu2 : q*r ≤ u^2) (hv2 : ρ*q ≤ v^2) :
    pairFactor N i j Q hQ f ≤ (u:ℝ) ∧
      squareFactor N i j Q hQ f ≤ (v:ℝ) :=
  ⟨sqrt_product_le hq hr hq0 hu hu2,
    sqrt_product_le hρ hq hρ0 hv hv2⟩

/-- The actual envelope is bounded before applying the rational kernels. -/
theorem fees_le (N : ℕ) (i : Fin 2) (j : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ Run1OwnedGroups.ownedQ N (sourceIndex i) j) (f : ℕ)
    (C : VariableConfig) (A B u v : ℚ)
    (hA : averagedA C f (sourceIndex i) j ≤ (A:ℝ))
    (hB : averagedB C (sourceIndex i) j ≤ (B:ℝ))
    (hp : pairFactor N i j Q hQ f ≤ (u:ℝ))
    (hs : squareFactor N i j Q hQ f ≤ (v:ℝ)) :
    pairFee N i j Q hQ f C ≤ (u * pairKernel i A B:ℚ) ∧
      squareFee N i j Q hQ f C ≤ (v * squareKernel i A B:ℚ) := by
  have ha := averagedA_nonneg C f (sourceIndex i) j
  have hb := averagedB_nonneg C (sourceIndex i) j
  have hu := (pairFactor_nonneg N i j Q hQ f).trans hp
  have hv := (squareFactor_nonneg N i j Q hQ f).trans hs
  have hAA := ha.trans hA
  have hBB := hb.trans hB
  have hk0 : (0:ℝ) ≤ (k0 i:ℝ) := by exact_mod_cast (coefficients_nonneg i).1
  have hk1 : (0:ℝ) ≤ (k1 i:ℝ) := by exact_mod_cast (coefficients_nonneg i).2.1
  have hk2 : (0:ℝ) ≤ (k2 i:ℝ) := by exact_mod_cast (coefficients_nonneg i).2.2
  unfold pairFee squareFee
  rw [actual_pair_kernel, actual_square_kernel]
  simp only [pairKernel, squareKernel, Rat.cast_mul, Rat.cast_add, Rat.cast_pow,
    Rat.cast_ofNat]
  constructor
  · gcongr
  · gcongr

/-- Total-Q formulation matches the exact intersection inside meanFee. -/
theorem meanFee_le (N : ℕ) (i : Fin 2) (j : Fin 5) (Q : Finset ℕ) (f : ℕ)
    (C : VariableConfig) (A B q r ρ u v : ℚ)
    (hA : averagedA C f (sourceIndex i) j ≤ (A:ℝ))
    (hB : averagedB C (sourceIndex i) j ≤ (B:ℝ))
    (hq : variance (qWindow N (sourceIndex i) j
      (Q ∩ Run1OwnedGroups.ownedQ N (sourceIndex i) j) Finset.inter_subset_right) f ≤ (q:ℝ))
    (hr : variance (rWindow N (sourceIndex i) j) f ≤ (r:ℝ))
    (hρ : ((conductorFibre f).card:ℝ) ≤ (ρ:ℝ))
    (hq0 : 0 ≤ q) (hρ0 : 0 ≤ ρ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu2 : q*r ≤ u^2) (hv2 : ρ*q ≤ v^2) :
    meanFee N i j Q f C ≤ (fee i A B u v:ℝ) := by
  have hs := factors_le N i j
    (Q ∩ Run1OwnedGroups.ownedQ N (sourceIndex i) j) Finset.inter_subset_right
    f q r ρ u v hq hr hρ hq0 hρ0 hu hv hu2 hv2
  have hh := fees_le N i j
    (Q ∩ Run1OwnedGroups.ownedQ N (sourceIndex i) j) Finset.inter_subset_right
    f C A B u v hA hB hs.1 hs.2
  simpa only [meanFee, fee, Rat.cast_min] using min_le_min hh.1 hh.2

end
end Section4Integration.Run1FeeRational

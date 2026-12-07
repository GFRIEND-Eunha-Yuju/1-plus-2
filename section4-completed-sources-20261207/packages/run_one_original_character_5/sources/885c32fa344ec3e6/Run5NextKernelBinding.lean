import Section4Integration.Run5NextParameterBridge

/-! The unchanged Mellin factor at the original paperCells 6 and 7. -/
namespace Section4Integration.Run5NextKernelBinding
open Section4.ConvertedLogMoments Section4.ConvertedMellinSharp
open Run1CharacterParameters Run5NextParameterBridge
open FirstCellCharacterAverage
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem selectedFactor_bounds (i : Fin 1) :
    0 ≤ selectedFactor 4 (logRight (sourceIndex i)) ∧
    selectedFactor 4 (logRight (sourceIndex i)) ≤ 1 := by
  fin_cases i <;>
    norm_num [sourceIndex, logRight, selectedFactor, sharpFactor,
      baseCorrection, ratioCoefficient, ratioBase,
      Section4.ConvertedMajorant.harmonic, Finset.sum_Icc_succ_top]

def squareKernel (A B : ℚ) : ℚ :=
  (79961/200000)*A^2 + (160191/100000)*A*B + (360801/200000)*B^2

theorem actual_square_kernel_le (i : Fin 1) (d A B : ℝ)
    (hd : 0 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    2 * selectedFactor 4 (logRight (sourceIndex i)) *
      envelopeCap (d*A^2/4) (d*(2*A*B)/4) (d*B^2/4) ≤
      d * ((79961/200000)*A^2 + (160191/100000)*A*B + (360801/200000)*B^2) := by
  have he : 0 ≤ envelopeCap (d*A^2/4) (d*(2*A*B)/4) (d*B^2/4) := by
    simp only [envelopeCap, momentCap]
    positivity
  calc
    _ ≤ 2 * 1 * envelopeCap (d*A^2/4) (d*(2*A*B)/4) (d*B^2/4) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (selectedFactor_bounds i).2 (by norm_num)) he
    _ = _ := by norm_num [envelopeCap, momentCap]; ring

end
end Section4Integration.Run5NextKernelBinding

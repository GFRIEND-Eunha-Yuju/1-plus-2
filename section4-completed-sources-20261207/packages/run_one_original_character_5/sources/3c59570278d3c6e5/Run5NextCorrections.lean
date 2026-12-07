import Section4Integration.Run67Corrections
import Section4Integration.Run5NextParameterBridge
namespace Section4Integration.Run5NextCorrections
open Run5NextParameterBridge
export Run67Corrections (power_fee_le deleted_unit_le train_factor_le square_mass_le)
theorem rectangle_upper_le (j : Fin 5) : upperMax j ≤ (251:ℚ)/10 := by
  fin_cases j <;> norm_num [upperMax,upperBase]
end Section4Integration.Run5NextCorrections

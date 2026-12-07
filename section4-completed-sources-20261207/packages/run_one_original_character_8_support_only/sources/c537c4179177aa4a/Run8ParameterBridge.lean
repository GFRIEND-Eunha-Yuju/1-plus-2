import Section4Integration.Run67ParameterBridge

/-! Exact global paper-row identities and one parameter rectangle for
original cell 8. These are source bindings, not a character certificate. -/
namespace Section4Integration.Run8ParameterBridge
open Section4 Section4.Strategy
open Run1CharacterParameters Run1OwnedGroups Run1SignedEnvelope
open Run2CharacterIntervalReuse Run1RampSubdivision
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def sourceIndex (i : Fin 1) : Fin 16 := ⟨i.val + 8, by omega⟩

theorem original_paper_index (i : Fin 1) :
    paperCells[i.val + 8]? = some (cell (sourceIndex i)) := by
  fin_cases i <;> rfl

theorem original_paper_rows :
    paperCells[8]? = some ⟨11264,11296,191257336,172088537,11590740,1⟩ := by rfl

def originalAllowance : Fin 1 → ℚ := ![11590740/10^9]

theorem allowance_eq_original (i : Fin 1) :
    characterAllowance (sourceIndex i) = originalAllowance i := by
  fin_cases i <;>
    norm_num [characterAllowance, originalAllowance, sourceIndex, cell, entry,
      strategyRun001, valueScale]

theorem original_log_interval (i : Fin 1) :
    logLeft (sourceIndex i) = (352 + i.val)/8 ∧
    logRight (sourceIndex i) = (353 + i.val)/8 := by
  fin_cases i <;> norm_num [logLeft, logRight, sourceIndex]

theorem original_switch (i : Fin 1) (j : Fin 5) :
    selectedSwitch (sourceIndex i) j = (if j = 0 then ⟨7,20,246,81⟩ else ⟨29,100,204,67⟩) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem original_q_cuts (i : Fin 1) (j : Fin 5) :
    qLeft (sourceIndex i) j = (![268/64,437/64,578/64,702/64,775/64] : Fin 5 → ℚ) j ∧
    qRight (sourceIndex i) j = (![437/64,578/64,702/64,775/64,832/64] : Fin 5 → ℚ) j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sourceIndex,qLeft,qRight,cut64,base64,top64,strategy,entry,strategyRun001]

def lowerMin : ℚ := 249/16
def lowerMax : ℚ := 249/16
def upperBase : Fin 5 → ℚ := ![390/16,1391/64,1250/64,1126/64,1053/64]
def upperMin (j : Fin 5) : ℚ := upperBase j
def upperMax (j : Fin 5) : ℚ := upperBase j + 79/100

theorem actual_lower (i : Fin 1) :
    logY (sourceIndex i) = lowerMin + i.val/16 := by
  fin_cases i <;> norm_num [sourceIndex, logY, lowerMin, strategy, entry, strategyRun001]

theorem actual_upper (i : Fin 1) (j : Fin 5) :
    upper (sourceIndex i) j = upperMin j + i.val/16 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sourceIndex, upper, upperMin, upperBase, logRight, qLeft, cut64,
      base64, top64, logY, strategy, entry, strategyRun001]

theorem lower_in_rectangle (i : Fin 1) :
    lowerMin ≤ logY (sourceIndex i) ∧ logY (sourceIndex i) ≤ lowerMax := by
  rw [actual_lower]
  fin_cases i <;> norm_num [lowerMin, lowerMax]

theorem narrow_upper_in_rectangle (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80) :
    (upperMin j : ℝ) ≤ narrowUpper (sourceIndex i) j k ∧
    narrowUpper (sourceIndex i) j k ≤ (upperMax j : ℝ) := by
  have hkR : (k : ℝ) ≤ 79 := by exact_mod_cast (show k ≤ 79 by omega)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hiR : (i.val : ℝ) = 0 := by exact_mod_cast (show i.val = 0 by omega)
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  simp only [narrowUpper, actual_upper, Rat.cast_add, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one, upperMin, upperMax]
  constructor <;> linarith

theorem completeOddPrimes_67 : Section4.RosserLogBins.completeOddPrimes (1/16) 67 =
    Section4.PrunedSelectedPrimeBindings.primes66 := Run67ParameterBridge.completeOddPrimes_67

end Section4Integration.Run8ParameterBridge

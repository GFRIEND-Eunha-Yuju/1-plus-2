import Section4Integration.Run2CharacterIntervalReuse

/-! Exact global paper-row identities and one parameter rectangle for the two
original cells 6 and 7. These are source bindings, not a character certificate. -/
namespace Section4Integration.Run67ParameterBridge
open Section4 Section4.Strategy
open Run1CharacterParameters Run1OwnedGroups Run1SignedEnvelope
open Run2CharacterIntervalReuse Run1RampSubdivision
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def sourceIndex (i : Fin 2) : Fin 16 := ⟨i.val + 6, by omega⟩

theorem original_paper_index (i : Fin 2) :
    paperCells[i.val + 6]? = some (cell (sourceIndex i)) := by
  fin_cases i <;> rfl

theorem original_paper_rows :
    paperCells[6]? = some ⟨11200,11232,189006556,174332792,6297121,1⟩ ∧
    paperCells[7]? = some ⟨11232,11264,187737922,173606867,5898781,1⟩ := by
  constructor <;> rfl

def originalAllowance : Fin 2 → ℚ := ![6297121/10^9,5898781/10^9]

theorem allowance_eq_original (i : Fin 2) :
    characterAllowance (sourceIndex i) = originalAllowance i := by
  fin_cases i <;>
    norm_num [characterAllowance, originalAllowance, sourceIndex, cell, entry,
      strategyRun001, valueScale]

theorem original_log_interval (i : Fin 2) :
    logLeft (sourceIndex i) = (350 + i.val)/8 ∧
    logRight (sourceIndex i) = (351 + i.val)/8 := by
  fin_cases i <;> norm_num [logLeft, logRight, sourceIndex]

theorem original_switch (i : Fin 2) (j : Fin 5) :
    selectedSwitch (sourceIndex i) j = ⟨29,100,203,67⟩ := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem q_cuts_eq_index6 (i : Fin 2) (j : Fin 5) :
    qLeft (sourceIndex i) j = qLeft 6 j ∧
    qRight (sourceIndex i) j = qRight 6 j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sourceIndex, qLeft, qRight, cut64, base64, top64, strategy, entry,
      strategyRun001]

def lowerMin : ℚ := 248/16
def lowerMax : ℚ := 249/16
def upperBase : Fin 5 → ℚ := ![386/16,1378/64,1239/64,1116/64,261/16]
def upperMin (j : Fin 5) : ℚ := upperBase j + 1/16
def upperMax (j : Fin 5) : ℚ := upperBase j + 1/8 + 79/100

theorem actual_lower (i : Fin 2) :
    logY (sourceIndex i) = lowerMin + i.val/16 := by
  fin_cases i <;> norm_num [sourceIndex, logY, lowerMin, strategy, entry, strategyRun001]

theorem actual_upper (i : Fin 2) (j : Fin 5) :
    upper (sourceIndex i) j = upperMin j + i.val/16 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sourceIndex, upper, upperMin, upperBase, logRight, qLeft, cut64,
      base64, top64, logY, strategy, entry, strategyRun001]

theorem lower_in_rectangle (i : Fin 2) :
    lowerMin ≤ logY (sourceIndex i) ∧ logY (sourceIndex i) ≤ lowerMax := by
  rw [actual_lower]
  fin_cases i <;> norm_num [lowerMin, lowerMax]

theorem narrow_upper_in_rectangle (i : Fin 2) (j : Fin 5) (k : ℕ) (hk : k < 80) :
    (upperMin j : ℝ) ≤ narrowUpper (sourceIndex i) j k ∧
    narrowUpper (sourceIndex i) j k ≤ (upperMax j : ℝ) := by
  have hkR : (k : ℝ) ≤ 79 := by exact_mod_cast (show k ≤ 79 by omega)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hiR : (i.val : ℝ) ≤ 1 := by exact_mod_cast (show i.val ≤ 1 by omega)
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  simp only [narrowUpper, actual_upper, Rat.cast_add, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one, upperMin, upperMax]
  constructor <;> linarith

open Section4.RosserLogBins Section4.PrunedSelectedPrimeBindings Section4.PrunedFirstCellLogs

theorem completeOddPrimes_67 : Section4.RosserLogBins.completeOddPrimes (1/16) 67 =
    Section4.PrunedSelectedPrimeBindings.primes66 := by
    apply (completeOddPrimes_decreasing (1/16) 67).eq_of_mem_iff
      (by decide : primes66.Pairwise (· > ·))
    intro p
    rw [mem_completeOddPrimes]
    have he : Real.exp ((1/16 : ℝ) * (67 : ℕ)) = Real.exp (67/16) := by congr 1; norm_num
    rw [he]
    have hupper : Real.exp (67/16:ℝ) < 67 := by
      calc
        _ < Real.exp (Real.log (67:ℝ)) := Real.exp_lt_exp.mpr (by linarith [log_67_grid.1])
        _ = _ := Real.exp_log (by norm_num)
    constructor
    · rintro ⟨hp,h3,hb⟩
      have hn : p < 67 := by exact_mod_cast lt_of_le_of_lt hb hupper
      exact (primes66_classified ⟨p,hn⟩).mpr ⟨hp,h3⟩
    · intro hp
      have hm := primes66_max p hp
      have hn : p < 67 := by omega
      obtain ⟨hprime,h3⟩ := (primes66_classified ⟨p,hn⟩).mp hp
      refine ⟨hprime,h3,?_⟩
      exact (show (p:ℝ) ≤ 61 by exact_mod_cast hm).trans
        (exp_66_bounds.1.le.trans (Real.exp_le_exp.mpr (by norm_num)))

end Section4Integration.Run67ParameterBridge

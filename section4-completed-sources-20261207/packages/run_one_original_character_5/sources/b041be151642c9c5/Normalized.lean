import Section4Integration.Run5NextConductorLiterals.Certified
import Section4Integration.Run5NextParameterBridge
import Section4Integration.FirstCellConductorLedger

/-! Original paperCell 5: exact cutoff67/capacity202 ledger.
Full undeleted survival and actual lcm gates are preserved. -/
namespace Section4Integration.Run5NextConductorLiterals.Normalized
open Section4 Section4.FiniteRosser Section4.RosserLogBins Section4.RosserArithmetic
open Section4.PrunedSelectedPrimeBindings
open Section4Integration.RosserDeletionDiscount
open Section4Integration.RosserDeletionTransfer
open Section4Integration.RosserRoundedTransfer
open Section4Integration.RosserSparseLedger
open Section4Integration.RosserLedgerTable
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- Global source index, fixed to the single original paper row. -/
def sourceIndex (i : Fin 1) : Fin 16 := Run5NextParameterBridge.sourceIndex i

theorem sourceIndex_zero : sourceIndex 0 = 5 := rfl

def capacity (_ : Fin 5) : ℕ := 202
def cutoff (_ : Fin 5) : ℕ := 67
def tablePrimes (_ : Fin 5) : List ℕ := FirstCellConductorLedger.tablePrimes 2

theorem tablePrimes_nodup (j : Fin 5) : (tablePrimes j).Nodup :=
  FirstCellConductorLedger.tablePrimes_nodup 2
theorem tablePrimes_primeTable (j : Fin 5) : PrimeTable (tablePrimes j) :=
  FirstCellConductorLedger.tablePrimes_primeTable 2
theorem tablePrimes_odd (j : Fin 5) : ∀ p ∈ tablePrimes j, 2 < p :=
  FirstCellConductorLedger.tablePrimes_odd 2
theorem tablePrimes_cost (j : Fin 5) : ∀ p ∈ tablePrimes j,
    logCost (1/16) p = tableCost p := FirstCellConductorLedger.tablePrimes_cost 2

theorem selected_capacity (i : Fin 1) (j : Fin 5) :
    (Run1CharacterParameters.selectedSwitch (sourceIndex i) j).capacity = capacity j := by
  change (Run1CharacterParameters.selectedSwitch (Run5NextParameterBridge.sourceIndex i) j).capacity = 202
  rw [Run5NextParameterBridge.original_switch]
theorem selected_cutoff (i : Fin 1) (j : Fin 5) :
    (Run1CharacterParameters.selectedSwitch (sourceIndex i) j).cutoffIndex = cutoff j := by
  change (Run1CharacterParameters.selectedSwitch (Run5NextParameterBridge.sourceIndex i) j).cutoffIndex = 67
  rw [Run5NextParameterBridge.original_switch]

noncomputable def fullPrimes (i : Fin 1) (j : Fin 5) : List ℕ :=
  completeOddPrimes (Run1CharacterParameters.strategy (sourceIndex i)).step
    (Run1CharacterParameters.selectedSwitch (sourceIndex i) j).cutoffIndex

theorem fullPrimes_eq_tablePrimes (i : Fin 1) (j : Fin 5) :
    fullPrimes i j = tablePrimes j := by
  unfold fullPrimes
  rw [Run1CharacterParameters.source_step, selected_cutoff]
  exact Run5NextParameterBridge.completeOddPrimes_67

def chains (_ : Fin 5) : List (List ℕ) := Table66.chains

def rows (_ : Fin 5) : List (List ℕ × ℤ) := Table66.backwardsRows

def upperCache (_ : Fin 5) : List (List ℕ × ℤ) := Table66.upperRows

def tableChains (j : Fin 5) : List (List ℕ) :=
  selections tableCost true (capacity j) (tablePrimes j)

theorem tableChains_eq_chains (j : Fin 5) : tableChains j = chains j :=
  chains66_exact

/-- The genuine rounded algorithm with actual source step, switch and prime table. -/
noncomputable def ledgerInteger (i : Fin 1) (j : Fin 5) (f : ℕ) : ℤ :=
  backwardsInteger (logCost (Run1CharacterParameters.strategy (sourceIndex i)).step)
    true (Run1CharacterParameters.selectedSwitch (sourceIndex i) j).capacity
    (fullPrimes i j) (conductorSubset (fullPrimes i j) f) scale

/-- Full-table survival, not a conductor-local or deleted-prime survival factor. -/
noncomputable def normalizedLedger (i : Fin 1) (j : Fin 5) (f : ℕ) : ℝ :=
  ((ledgerInteger i j f : ℝ) / scale) / survival (fullPrimes i j).toFinset

def rho (j : Fin 5) : ℕ :=
  2689513670928960500625

def phi (j : Fin 5) : ℕ :=
  15433667505888952320000

def rowValue (j : Fin 5) (z : ℤ) : ℚ :=
  ((z : ℚ) / scale) / ((rho j : ℚ) / phi j)

def literalRows (j : Fin 5) : List (ℕ × ℚ) :=
  (rows j).map (fun r => (r.1.prod, rowValue j r.2))

theorem survivalNumerator_eq_rho (j : Fin 5) :
    survivalNumerator (tablePrimes j).toFinset = rho j := by
  dsimp only [tablePrimes, rho]
  decide +kernel

theorem survivalDenominator_eq_phi (j : Fin 5) :
    survivalDenominator (tablePrimes j).toFinset = phi j := by
  dsimp only [tablePrimes, phi]
  decide +kernel

theorem full_survival (i : Fin 1) (j : Fin 5) :
    survival (fullPrimes i j).toFinset = (rho j : ℝ) / (phi j : ℝ) := by
  rw [fullPrimes_eq_tablePrimes]
  rw [survival_eq_ratio _ (fun p hp => tablePrimes_odd j p (List.mem_toFinset.mp hp))]
  rw [survivalNumerator_eq_rho, survivalDenominator_eq_phi]

theorem rowValue_cast (i : Fin 1) (j : Fin 5) (z : ℤ) :
    (rowValue j z : ℝ) = ((z : ℝ) / scale) / survival (fullPrimes i j).toFinset := by
  rw [full_survival]
  simp [rowValue]

theorem ledgerInteger_eq_sparse (i : Fin 1) (j : Fin 5) (f : ℕ) :
    ledgerInteger i j f = sparseBackwards (chains j) (conductorSubset (tablePrimes j) f) scale := by
  unfold ledgerInteger
  rw [Run1CharacterParameters.source_step, selected_capacity, fullPrimes_eq_tablePrimes]
  rw [backwardsInteger_congr_cost (logCost (1/16)) tableCost (tablePrimes j) (tablePrimes_cost j)]
  rw [backwardsInteger_eq_sparseBackwards tableCost (tablePrimes j)
    (tablePrimes_nodup j) (tablePrimes_primeTable j)]
  change sparseBackwards (tableChains j) _ _ = _
  rw [tableChains_eq_chains]

theorem sparseBackwards_eq_cached (j : Fin 5) (F : Finset ℕ) :
    sparseBackwards (chains j) F scale = cachedBackwards (upperCache j) F := by
  exact sparseBackwards66_eq_cached F

theorem rows_exact (j : Fin 5) :
    (chains j).map (fun ds => (ds, sparseBackwards (chains j) ds.toFinset scale)) = rows j := by
  exact sparseBackwardsRows66_exact

theorem ledgerInteger_eq_cached (i : Fin 1) (j : Fin 5) (f : ℕ) :
    ledgerInteger i j f = cachedBackwards (upperCache j) (conductorSubset (tablePrimes j) f) := by
  rw [ledgerInteger_eq_sparse, sparseBackwards_eq_cached]

theorem normalizedLedger_eq_cached (i : Fin 1) (j : Fin 5) (f : ℕ) :
    normalizedLedger i j f =
      (rowValue j (cachedBackwards (upperCache j) (conductorSubset (tablePrimes j) f)) : ℝ) := by
  rw [rowValue_cast (i := i)]
  unfold normalizedLedger
  rw [ledgerInteger_eq_cached]

theorem conductorSubset_chain (j : Fin 5) {ds : List ℕ} (hds : ds ∈ chains j) :
    conductorSubset (tablePrimes j) ds.prod = ds.toFinset := by
  rw [← tableChains_eq_chains] at hds
  have hsub := ((mem_selections_iff tableCost (tablePrimes j) ds true (capacity j)).mp hds).1
  have hprod : (∏ p ∈ ds.toFinset, p) = ds.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) ((tablePrimes_nodup j).sublist hsub)
  rw [← hprod]
  apply conductorSubset_eq_of_product (tablePrimes_nodup j) (tablePrimes_primeTable j)
  intro p hp
  exact List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hp))

theorem row_spec (j : Fin 5) {ds : List ℕ} {z : ℤ} (hrow : (ds,z) ∈ rows j) :
    ds ∈ chains j ∧ sparseBackwards (chains j) ds.toFinset scale = z := by
  rw [← rows_exact] at hrow
  obtain ⟨es, hes, he⟩ := List.mem_map.mp hrow
  have hd : es = ds := congrArg Prod.fst he
  subst es
  exact ⟨hes, congrArg Prod.snd he⟩

theorem ledgerInteger_eq_literalRow (i : Fin 1) (j : Fin 5) {ds : List ℕ} {z : ℤ}
    (hrow : (ds,z) ∈ rows j) : ledgerInteger i j ds.prod = z := by
  obtain ⟨hds,hz⟩ := row_spec j hrow
  rw [ledgerInteger_eq_sparse, conductorSubset_chain j hds]
  exact hz

theorem normalizedLedger_eq_literalRow (i : Fin 1) (j : Fin 5) {ds : List ℕ} {z : ℤ}
    (hrow : (ds,z) ∈ rows j) : normalizedLedger i j ds.prod = (rowValue j z : ℝ) := by
  rw [rowValue_cast (i := i)]
  unfold normalizedLedger
  rw [ledgerInteger_eq_literalRow i j hrow]

theorem normalizedLedger_eq_literalRow_of_subset (i : Fin 1) (j : Fin 5) (f : ℕ)
    {ds : List ℕ} {z : ℤ} (hrow : (ds,z) ∈ rows j)
    (hsubset : conductorSubset (tablePrimes j) f = ds.toFinset) :
    normalizedLedger i j f = (rowValue j z : ℝ) := by
  obtain ⟨_,hz⟩ := row_spec j hrow
  rw [rowValue_cast (i := i)]
  unfold normalizedLedger
  rw [ledgerInteger_eq_sparse, hsubset, hz]

theorem normalizedLedger_rows (i : Fin 1) (j : Fin 5) :
    (rows j).map (fun r => (r.1.prod, normalizedLedger i j r.1.prod)) =
      (literalRows j).map (fun r => (r.1, (r.2 : ℝ))) := by
  unfold literalRows
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_def, normalizedLedger_eq_literalRow i j hr]

/-- The q67 correction is not zeroed: evaluate the same actual ledger at lcm. -/
theorem normalizedLedger_lcm67_eq_cached (i : Fin 1) (j : Fin 5) (f : ℕ) :
    normalizedLedger i j (Nat.lcm f 67) =
      (rowValue j (cachedBackwards (upperCache j)
        (conductorSubset (tablePrimes j) (Nat.lcm f 67))) : ℝ) :=
  normalizedLedger_eq_cached i j (Nat.lcm f 67)

theorem normalizedLedger_lcm67_eq_literalRow_of_subset (i : Fin 1) (j : Fin 5) (f : ℕ)
    {ds : List ℕ} {z : ℤ} (hrow : (ds,z) ∈ rows j)
    (hsubset : conductorSubset (tablePrimes j) (Nat.lcm f 67) = ds.toFinset) :
    normalizedLedger i j (Nat.lcm f 67) = (rowValue j z : ℝ) :=
  normalizedLedger_eq_literalRow_of_subset i j (Nat.lcm f 67) hrow hsubset

end Section4Integration.Run5NextConductorLiterals.Normalized

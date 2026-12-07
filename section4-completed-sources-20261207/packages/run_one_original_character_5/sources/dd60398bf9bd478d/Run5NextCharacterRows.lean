import Section4Integration.Run5NextSquareFee
import Section4Integration.Run5NextNoExceptionalQ
import Mathlib.Data.Rat.BigOperators

/-! Original cutoff67/capacity202 rows. Off-ledger gate preimages have zero
coefficient; every remaining term uses its actual conductor and signed ledger. -/
namespace Section4Integration.Run5NextCharacterRows
open Section4 Section4.FiniteRosser Section4.RosserArithmetic
open Run5NextConductorLiterals.Normalized Run5NextLedgerConsumer Run5NextLedgerIntegral
open Run5NextMeanLedger Run5NextQMomentRational Run5NextAverageTransfer
open FirstCellConductorProducts FirstCellPrimeLogRational
open FirstCellSignedCumulativeCertificate (config)
open Run1OwnedGroups
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem row_primeChain (j : Fin 5) {ds : List ℕ} {z : ℤ}
    (hr : (ds,z) ∈ rows j) : ds.Nodup ∧ PrimeTable ds := by
  have hd := (row_spec j hr).1
  rw [← tableChains_eq_chains] at hd
  have hs := ((mem_selections_iff Section4.PrunedSelectedPrimeBindings.tableCost
    (tablePrimes j) ds true (capacity j)).mp hd).1
  exact ⟨(tablePrimes_nodup j).sublist hs,(tablePrimes_primeTable j).sublist hs⟩

theorem row_log_support (j : Fin 5) {ds : List ℕ} {z : ℤ}
    (hr : (ds,z) ∈ rows j) : ∀ p ∈ ds, p ∈ primes := by
  have hd := (row_spec j hr).1
  rw [← tableChains_eq_chains] at hd
  have hs := ((mem_selections_iff Section4.PrunedSelectedPrimeBindings.tableCost
    (tablePrimes j) ds true (capacity j)).mp hd).1
  have ht : ∀ p ∈ tablePrimes j, p ∈ primes := by
    change ∀ p ∈ FirstCellConductorLedger.tablePrimes 2, p ∈ primes
    decide +kernel
  exact fun p hp => ht p (hs.subset hp)

def rootValue (n : ℕ) : ℚ := (n:ℚ)/10^6
structure Witness where
  square : ℕ
  cap : ℕ
  deriving DecidableEq

def value (j : Fin 5) (ds : List ℕ) (c : Witness) : ℚ :=
  rootValue c.square * Run5NextKernelBinding.squareKernel (aUpper j ds) (bUpper j)

def rowRational (j : Fin 5) (r : List ℕ × ℤ) (c : Witness) : ℚ :=
  if 0 < r.1.prod ∧ r.1.prod ≠ 1 then rowValue j r.2 * value j r.1 c else 0

def RowCertificate (j : Fin 5) (r : List ℕ × ℤ) (c : Witness) : Prop :=
  0 ≤ rowValue j r.2 ∧
  (primitiveCount r.1:ℚ)*qVariance j r.1 ≤ (rootValue c.square)^2 ∧
  rowRational j r c ≤ rootValue c.cap
instance (j : Fin 5) (r : List ℕ × ℤ) (c : Witness) :
    Decidable (RowCertificate j r c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def actualRow (N : ℕ) (i : Fin 1) (j : Fin 5) (r : List ℕ × ℤ) : ℝ :=
  if 0 < r.1.prod ∧ r.1.prod ≠ 1 then (rowValue j r.2:ℝ) *
    meanFee N i j (ownedQ N (sourceIndex i) j) r.1.prod config else 0

theorem row_certificate_sound (N : ℕ) (i : Fin 1) (j : Fin 5)
    (ha : Certificate j) (r : List ℕ × ℤ) (c : Witness)
    (hr : r ∈ rows j) (hc : RowCertificate j r c) :
    actualRow N i j r ≤ (rootValue c.cap:ℝ) := by
  obtain ⟨hz,hv,hcap⟩ := hc
  have hs := row_primeChain j hr
  have hm := Run5NextSquareFee.meanFee_le N i j (ownedQ N (sourceIndex i) j)
    r.1 hs.1 hs.2 ha (row_log_support j hr) (rootValue c.square)
    (by unfold rootValue; positivity) hv
  have hb : actualRow N i j r ≤ (rowRational j r c:ℝ) := by
    by_cases hf : 0 < r.1.prod ∧ r.1.prod ≠ 1
    · simp only [actualRow,rowRational,ite_eq_left hf,Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left hm (Rat.cast_nonneg.mpr hz)
    · simp only [actualRow,rowRational,ite_eq_right hf,Rat.cast_zero,le_refl]
  exact hb.trans (Rat.cast_le.mpr hcap)

theorem actual_integral_le_rows (N : ℕ) (i : Fin 1) (j : Fin 5) :
    meanLedgerIntegral N i j config ≤ ((rows j).map (actualRow N i j)).sum := by
  let P := fun f : ℕ => 0 < f ∧ f ≠ 1
  let F := fun f => meanFee N i j (ownedQ N (sourceIndex i) j) f config
  have hs : (ledgerCarrier j).filter P ⊆ fixedCarrier i j := by
    intro f hf
    obtain ⟨hc,hp⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc,hp⟩
  have hz : ∀ f ∈ fixedCarrier i j, f ∉ (ledgerCarrier j).filter P →
      coefficientLedger i j f * F f = 0 := by
    intro f hf hn
    have hp : P f := (Finset.mem_filter.mp hf).2
    have hc : f ∉ ledgerCarrier j := fun h => hn (Finset.mem_filter.mpr ⟨h,hp⟩)
    simp only [coefficientLedger,ite_eq_right hc,zero_mul]
  calc
    _ ≤ ∑ f ∈ fixedCarrier i j, meanLedgerFee N i j f config :=
      Finset.sum_le_sum (fun _ _ => min_le_right _ _)
    _ = ∑ f ∈ fixedCarrier i j, coefficientLedger i j f * F f := by
      apply Finset.sum_congr rfl
      intro f _
      exact Run5NextNoExceptionalQ.meanLedgerFee_eq N i j f config
    _ = ∑ f ∈ (ledgerCarrier j).filter P, coefficientLedger i j f * F f :=
      (Finset.sum_subset hs hz).symm
    _ = ∑ f ∈ (ledgerCarrier j).filter P, normalizedLedger i j f * F f := by
      apply Finset.sum_congr rfl
      intro f hf
      simp only [coefficientLedger,ite_eq_left (Finset.mem_filter.mp hf).1]
    _ = ((chains j).map (fun ds => if P ds.prod then
        normalizedLedger i j ds.prod * F ds.prod else 0)).sum :=
      sum_ledgerCarrier_eq_chainSum j P _
    _ = _ := by
      rw [← rows_exact, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro ds hd
      have hr : (ds,Section4Integration.RosserSparseLedger.sparseBackwards
          (chains j) ds.toFinset Run5NextConductorLiterals.scale) ∈ rows j := by
        rw [← rows_exact]
        exact List.mem_map.mpr ⟨ds,hd,rfl⟩
      simp only [Function.comp_def,actualRow,normalizedLedger_eq_literalRow i j hr]
      rfl

theorem checked_rows_le (N : ℕ) (i : Fin 1) (j : Fin 5) (ha : Certificate j)
    (rs : List (List ℕ × ℤ)) (cs : List Witness)
    (hc : List.Forall₂ (RowCertificate j) rs cs) (hs : ∀ r ∈ rs, r ∈ rows j) :
    (rs.map (actualRow N i j)).sum ≤ ((cs.map (fun c => rootValue c.cap)).sum:ℝ) := by
  induction hc with
  | nil => simp
  | @cons r c rs cs hr hc ih =>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add]
    exact add_le_add (row_certificate_sound N i j ha r c (hs r (by simp)) hr)
      (ih (fun x hx => hs x (by simp [hx])))

theorem append_checked (j : Fin 5) {xs ys : List (List ℕ × ℤ)} {cs ds : List Witness}
    (h : List.Forall₂ (RowCertificate j) xs cs) (k : List.Forall₂ (RowCertificate j) ys ds) :
    List.Forall₂ (RowCertificate j) (xs ++ ys) (cs ++ ds) := by
  induction h with
  | nil => exact k
  | cons hr ht ih => exact List.Forall₂.cons hr ih

end
end Section4Integration.Run5NextCharacterRows

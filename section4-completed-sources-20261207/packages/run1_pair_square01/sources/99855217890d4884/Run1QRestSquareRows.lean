import Section4Integration.Run1Q1ConductorRational
import Section4Integration.Run1Q2ConductorRational
import Section4Integration.Run1Q3ConductorRational
import Section4Integration.Run1Q4ConductorRational
import Section4Integration.Run1Q0ConductorRational
import Section4Integration.Run1RowReduction
import Mathlib.Data.Rat.BigOperators

/-! Generic checked row-sum consumer for original cell 1, groups 1--4.
The shifted-envelope hypotheses are explicit and must be discharged from the
actual source envelope. This module alone certifies no group or source cell.
The exceptional prime-67 correction is absent only after proving j is nonzero. -/
namespace Section4Integration.Run1QRestSquareRows
open Section4 Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1FeeRational Section4Integration.Run1SquareFeeRational
open Section4Integration.FirstCellConductorProducts
open Section4Integration.FirstCellPrimeLogRational
open Section4Integration.Run1SignedEnvelope Section4Integration.Run1MeanLedger
open Section4Integration.Run1RowReduction Section4Integration.Run1OwnedGroups
open Section4Integration.Run1CharacterParameters Section4Integration.Run1FiniteMeans
open FirstCellCharacterAverage
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def qVariance (j : Fin 5) (ds : List ℕ) : ℚ :=
  match j.val with
  | 0 => Run1Q0ConductorRational.qVariance ds
  | 1 => Run1Q1ConductorRational.qVariance ds
  | 2 => Run1Q2ConductorRational.qVariance ds
  | 3 => Run1Q3ConductorRational.qVariance ds
  | _ => Run1Q4ConductorRational.qVariance ds

theorem actual_variance_le (N : ℕ) (j : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N 1 j) (ds : List ℕ)
    (hn : ds.Nodup) (hp : PrimeTable ds) :
    variance (qWindow N 1 j Q hQ) ds.prod ≤ (qVariance j ds:ℝ) := by
  fin_cases j
  · exact Run1Q0ConductorRational.actual_variance_le N Q hQ ds hn hp
  · exact Run1Q1ConductorRational.actual_variance_le N Q hQ ds hn hp
  · exact Run1Q2ConductorRational.actual_variance_le N Q hQ ds hn hp
  · exact Run1Q3ConductorRational.actual_variance_le N Q hQ ds hn hp
  · exact Run1Q4ConductorRational.actual_variance_le N Q hQ ds hn hp

def aUpper (A S : ℚ) (ds : List ℕ) : ℚ :=
  A + S * (ds.map primeLogUpper).sum

def rootValue (n : ℕ) : ℚ := (n:ℚ)/10^6

def squareValue (A S B : ℚ) (ds : List ℕ) (n : ℕ) : ℚ :=
  rootValue n * squareKernel 0 (aUpper A S ds) B

structure AveragedBounds (j : Fin 5) (C : VariableConfig) (A S B : ℚ) : Prop where
  slope_nonneg : 0 ≤ S
  a_le : ∀ f : ℕ, 0 < f → averagedA C f 1 j ≤ (A:ℝ) + (S:ℝ) * Real.log (f:ℝ)
  b_le : averagedB C 1 j ≤ (B:ℝ)

theorem actual_fee_le (N : ℕ) (j : Fin 5) (Q : Finset ℕ) (ds : List ℕ)
    (hn : ds.Nodup) (hp : PrimeTable ds)
    (hl : ∀ p ∈ ds, p ∈ primes) (C : VariableConfig) (A S B : ℚ)
    (hb : AveragedBounds j C A S B) (v : ℕ)
    (hv2 : (primitiveCount ds:ℚ)*qVariance j ds ≤ (rootValue v)^2) :
    meanFee N 0 j Q ds.prod C ≤ (squareValue A S B ds v:ℝ) := by
  apply meanFee_le_square N 0 j Q ds.prod C (aUpper A S ds) B (qVariance j ds)
    (primitiveCount ds:ℚ) (rootValue v)
  · have hs : (0:ℝ) ≤ (S:ℝ) := by exact_mod_cast hb.slope_nonneg
    have h := (hb.a_le ds.prod (FirstCellConductorProducts.prod_pos hp)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (log_prod_le ds hl) hs) (A:ℝ))
    simpa only [sourceIndex_zero, aUpper, Rat.cast_add, Rat.cast_mul] using h
  · exact hb.b_le
  · exact actual_variance_le N j _ Finset.inter_subset_right ds hn hp
  · rw [conductorFibre_card_eq hn hp]
    simp only [Rat.cast_natCast, le_refl]
  · positivity
  · unfold rootValue; positivity
  · exact hv2

section executableRow
local instance (f : ℕ) : Decidable (nonprincipal f) :=
  inferInstanceAs (Decidable (0 < f ∧ f ≠ 1))

def rowRational (j : Fin 5) (A S B : ℚ) (r : List ℕ × ℤ) (c : ℕ × ℕ) : ℚ :=
  if nonprincipal r.1.prod then rowValue j r.2 * squareValue A S B r.1 c.1 else 0
end executableRow

def RowCertificate (j : Fin 5) (A S B : ℚ) (r : List ℕ × ℤ) (c : ℕ × ℕ) : Prop :=
  0 ≤ rowValue j r.2 ∧
  (primitiveCount r.1:ℚ)*qVariance j r.1 ≤ (rootValue c.1)^2 ∧
  rowRational j A S B r c ≤ rootValue c.2

instance (j : Fin 5) (A S B : ℚ) (r : List ℕ × ℤ) (c : ℕ × ℕ) :
    Decidable (RowCertificate j A S B r c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def actualRow (N : ℕ) (j : Fin 5) (C : VariableConfig) (r : List ℕ × ℤ) : ℝ :=
  if nonprincipal r.1.prod then
    (rowValue j r.2:ℝ) * meanFee N 0 j (ownedQ N 1 j) r.1.prod C else 0

theorem row_certificate_sound (N : ℕ) (j : Fin 5) (C : VariableConfig) (A S B : ℚ)
    (hb : AveragedBounds j C A S B) (r : List ℕ × ℤ) (c : ℕ × ℕ)
    (hr : r ∈ rows j) (hc : RowCertificate j A S B r c) :
    actualRow N j C r ≤ (rootValue c.2:ℝ) := by
  obtain ⟨hz,hv,hcap⟩ := hc
  have hs := Run1Q0ConductorRational.row_primeChain j hr
  have hl := Run1Q0ConductorRational.row_log_support j hr
  have hm := actual_fee_le N j (ownedQ N 1 j) r.1 hs.1 hs.2 hl C A S B hb c.1 hv
  have hh : actualRow N j C r ≤ (rowRational j A S B r c:ℝ) := by
    by_cases hf : nonprincipal r.1.prod
    · rw [actualRow, rowRational, if_pos hf, if_pos hf, Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left hm (by exact_mod_cast hz)
    · simp only [actualRow, rowRational, if_neg hf, Rat.cast_zero, le_refl]
  exact hh.trans (by exact_mod_cast hcap)

theorem actual_integral_le_rows (N : ℕ) (j : Fin 5) (hj : j ≠ 0) (C : VariableConfig) :
    meanLedgerIntegral N 0 j C ≤ ((rows j).map (actualRow N j C)).sum := by
  have h := meanLedgerIntegral_le_uniformRows N 0 j C
  simp only [hj, if_false, add_zero, sourceIndex_zero] at h
  simp only [rowSum, literalRows, List.map_map] at h
  exact h

theorem checked_rows_le (N : ℕ) (j : Fin 5) (C : VariableConfig) (A S B : ℚ)
    (hb : AveragedBounds j C A S B) (rs : List (List ℕ × ℤ)) (cs : List (ℕ × ℕ))
    (hc : List.Forall₂ (RowCertificate j A S B) rs cs)
    (hs : ∀ r ∈ rs, r ∈ rows j) :
    (rs.map (actualRow N j C)).sum ≤ ((cs.map (fun c => rootValue c.2)).sum:ℝ) := by
  induction hc with
  | nil => simp
  | @cons r c rs cs hr hc ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    exact add_le_add (row_certificate_sound N j C A S B hb r c (hs r (by simp)) hr)
      (ih (fun x hx => hs x (by simp [hx])))

end
end Section4Integration.Run1QRestSquareRows

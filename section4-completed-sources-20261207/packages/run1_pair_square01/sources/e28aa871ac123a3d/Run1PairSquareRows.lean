import Section4Integration.Run1QRestSquareRows
import Section4Integration.Run1RConductorRational

/-! Checked actual-conductor pair/square minimum for original source cell 1.
The shifted-envelope assumption remains explicit until separately certified.
The exceptional prime-67 contribution may be omitted only for j ≠ 0. -/
namespace Section4Integration.Run1PairSquareRows
open Section4 Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1FeeRational
open Section4Integration.FirstCellConductorProducts
open Section4Integration.FirstCellPrimeLogRational
open Section4Integration.Run1SignedEnvelope Section4Integration.Run1MeanLedger
open Section4Integration.Run1RowReduction Section4Integration.Run1OwnedGroups
open Section4Integration.Run1CharacterParameters Section4Integration.Run1FiniteMeans
open FirstCellCharacterAverage
open FirstCellVariableIntegral (VariableConfig)
open Run1QRestSquareRows (qVariance aUpper rootValue AveragedBounds actualRow)
open Run1RConductorRational (rVariance)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def minValue (A S B : ℚ) (ds : List ℕ) (u v : ℕ) : ℚ :=
  fee 0 (aUpper A S ds) B (rootValue u) (rootValue v)

theorem actual_fee_le (N : ℕ) (j : Fin 5) (Q : Finset ℕ) (ds : List ℕ)
    (hn : ds.Nodup) (hp : PrimeTable ds)
    (hl : ∀ p ∈ ds, p ∈ primes) (C : VariableConfig) (A S B : ℚ)
    (hb : AveragedBounds j C A S B) (u v : ℕ)
    (hq0 : 0 ≤ qVariance j ds)
    (hu2 : qVariance j ds * rVariance j ds ≤ (rootValue u)^2)
    (hv2 : (primitiveCount ds:ℚ)*qVariance j ds ≤ (rootValue v)^2) :
    meanFee N 0 j Q ds.prod C ≤ (minValue A S B ds u v:ℝ) := by
  apply meanFee_le N 0 j Q ds.prod C (aUpper A S ds) B (qVariance j ds)
    (rVariance j ds) (primitiveCount ds:ℚ) (rootValue u) (rootValue v)
  · have hs : (0:ℝ) ≤ (S:ℝ) := by exact_mod_cast hb.slope_nonneg
    have h := (hb.a_le ds.prod (FirstCellConductorProducts.prod_pos hp)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (log_prod_le ds hl) hs) (A:ℝ))
    simpa only [sourceIndex_zero, aUpper, Rat.cast_add, Rat.cast_mul] using h
  · exact hb.b_le
  · exact Run1QRestSquareRows.actual_variance_le N j _ Finset.inter_subset_right ds hn hp
  · exact Run1RConductorRational.actual_variance_le N j ds hn hp
  · rw [conductorFibre_card_eq hn hp]
    simp only [Rat.cast_natCast, le_refl]
  · exact hq0
  · positivity
  · unfold rootValue; positivity
  · unfold rootValue; positivity
  · exact hu2
  · exact hv2

section executableRow
local instance (f : ℕ) : Decidable (nonprincipal f) :=
  inferInstanceAs (Decidable (0 < f ∧ f ≠ 1))

def rowRational (j : Fin 5) (A S B : ℚ) (r : List ℕ × ℤ) (c : ℕ × ℕ × ℕ) : ℚ :=
  if nonprincipal r.1.prod then
    rowValue j r.2 * minValue A S B r.1 c.1 c.2.1 else 0
end executableRow

def RowCertificate (j : Fin 5) (A S B : ℚ) (r : List ℕ × ℤ) (c : ℕ × ℕ × ℕ) : Prop :=
  0 ≤ rowValue j r.2 ∧ 0 ≤ qVariance j r.1 ∧
  qVariance j r.1 * rVariance j r.1 ≤ (rootValue c.1)^2 ∧
  (primitiveCount r.1:ℚ)*qVariance j r.1 ≤ (rootValue c.2.1)^2 ∧
  rowRational j A S B r c ≤ rootValue c.2.2

instance (j : Fin 5) (A S B : ℚ) (r : List ℕ × ℤ) (c : ℕ × ℕ × ℕ) :
    Decidable (RowCertificate j A S B r c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem row_certificate_sound (N : ℕ) (j : Fin 5) (C : VariableConfig) (A S B : ℚ)
    (hb : AveragedBounds j C A S B) (r : List ℕ × ℤ) (c : ℕ × ℕ × ℕ)
    (hr : r ∈ rows j) (hc : RowCertificate j A S B r c) :
    actualRow N j C r ≤ (rootValue c.2.2:ℝ) := by
  obtain ⟨hz,hq,hu,hv,hcap⟩ := hc
  have hs := Run1Q0ConductorRational.row_primeChain j hr
  have hl := Run1Q0ConductorRational.row_log_support j hr
  have hm := actual_fee_le N j (ownedQ N 1 j) r.1 hs.1 hs.2 hl C A S B hb c.1 c.2.1 hq hu hv
  have hh : actualRow N j C r ≤ (rowRational j A S B r c:ℝ) := by
    by_cases hf : nonprincipal r.1.prod
    · rw [actualRow, rowRational, if_pos hf, if_pos hf, Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left hm (by exact_mod_cast hz)
    · simp only [actualRow, rowRational, if_neg hf, Rat.cast_zero, le_refl]
  exact hh.trans (by exact_mod_cast hcap)

theorem checked_rows_le (N : ℕ) (j : Fin 5) (C : VariableConfig) (A S B : ℚ)
    (hb : AveragedBounds j C A S B) (rs : List (List ℕ × ℤ)) (cs : List (ℕ × ℕ × ℕ))
    (hc : List.Forall₂ (RowCertificate j A S B) rs cs)
    (hs : ∀ r ∈ rs, r ∈ rows j) :
    (rs.map (actualRow N j C)).sum ≤ ((cs.map (fun c => rootValue c.2.2)).sum:ℝ) := by
  induction hc with
  | nil => simp
  | @cons r c rs cs hr hc ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    exact add_le_add (row_certificate_sound N j C A S B hb r c (hs r (by simp)) hr)
      (ih (fun x hx => hs x (by simp [hx])))

end
end Section4Integration.Run1PairSquareRows

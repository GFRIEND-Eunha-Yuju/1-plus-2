import Section4Integration.Run1Q0ConductorRational
import Section4Integration.Run1RowReduction
import Section4Integration.Run1ShiftedEnvelope.Average
import Mathlib.Data.Rat.BigOperators

/-! An exact rational row certificate for the original Run1 cell 1, group 0.
The exceptional f/67 conductor keeps the coefficient of the original f row.
No final character-budget or whole-cell premise is assumed. -/
namespace Section4Integration.Run1Q0SquareRows
open Section4 Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1Q0ConductorRational
open Section4Integration.Run1FeeRational
open Section4Integration.FirstCellConductorProducts
open Section4Integration.FirstCellPrimeLogRational
open Section4Integration.Run1SignedEnvelope Section4Integration.Run1MeanLedger
open Section4Integration.Run1RowReduction Section4Integration.Run1OwnedGroups
open FirstCellCharacterAverage FirstCellSignedCumulativeCertificate
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def aUpper (ds : List ℕ) : ℚ :=
  1376964321/10^9 + (639698864/10^9) * (ds.map primeLogUpper).sum

def bUpper : ℚ := 639666676/10^9

def rootValue (n : ℕ) : ℚ := (n:ℚ)/10^6

def squareValue (ds : List ℕ) (n : ℕ) : ℚ :=
  rootValue n * squareKernel 0 (aUpper ds) bUpper

section executableRow

local instance (f : ℕ) : Decidable (nonprincipal f) :=
  inferInstanceAs (Decidable (0 < f ∧ f ≠ 1))

def rowRational (r : List ℕ × ℤ) (c : ℕ × ℕ × ℕ) : ℚ :=
  if nonprincipal r.1.prod then rowValue 0 r.2 *
    (squareValue r.1 c.1 +
      (if 67 ∣ r.1.prod then squareValue r.1 c.1 else 0) +
      (if 67 ∣ r.1.prod ∧ nonprincipal (r.1.prod/67)
        then squareValue (r.1.erase 67) c.2.1 else 0)) else 0

end executableRow

/-- Certificates use natural numerators; all roots and row caps round upward. -/
def RowCertificate (r : List ℕ × ℤ) (c : ℕ × ℕ × ℕ) : Prop :=
  0 ≤ rowValue 0 r.2 ∧
  (primitiveCount r.1:ℚ)*qVariance r.1 ≤ (rootValue c.1)^2 ∧
  (67 ∣ r.1.prod → (r.1.erase 67).prod = r.1.prod/67) ∧
  (primitiveCount (r.1.erase 67):ℚ)*qVariance (r.1.erase 67) ≤
    (rootValue c.2.1)^2 ∧
  rowRational r c ≤ rootValue c.2.2

instance (r : List ℕ × ℤ) (c : ℕ × ℕ × ℕ) : Decidable (RowCertificate r c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem actual_fee_le (N : ℕ) (Q : Finset ℕ) (ds : List ℕ)
    (hn : ds.Nodup) (hp : PrimeTable ds)
    (hl : ∀ p ∈ ds, p ∈ primes) (v : ℕ)
    (hv2 : (primitiveCount ds:ℚ)*qVariance ds ≤ (rootValue v)^2) :
    meanFee N 0 0 Q ds.prod config ≤ (squareValue ds v:ℝ) := by
  apply actual_meanFee_le N Q ds hn hp config (aUpper ds) bUpper (rootValue v)
  · have ha := Run1ShiftedEnvelope.averagedA_one_zero_le ds.prod
      (FirstCellConductorProducts.prod_pos hp)
    have hb := mul_le_mul_of_nonneg_left (log_prod_le ds hl)
      (by norm_num : (0:ℝ) ≤ 639698864/10^9)
    have h := ha.trans (add_le_add_right hb ((1376964321:ℝ)/10^9))
    simpa only [aUpper, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat] using h
  · simpa only [bUpper, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
      Run1ShiftedEnvelope.averagedB_one_zero_le
  · unfold rootValue; positivity
  · exact hv2

def combinedFee (N f : ℕ) : ℝ :=
  meanFee N 0 0 (ownedQ N 1 0) f config +
    (if 67 ∣ f then meanFee N 0 0 {67} f config else 0) +
    (if 67 ∣ f ∧ nonprincipal (f/67)
      then meanFee N 0 0 {67} (f/67) config else 0)

def actualRow (N : ℕ) (r : List ℕ × ℤ) : ℝ :=
  if nonprincipal r.1.prod then (rowValue 0 r.2:ℝ)*combinedFee N r.1.prod else 0

theorem row_certificate_sound (N : ℕ) (r : List ℕ × ℤ) (c : ℕ × ℕ × ℕ)
    (hr : r ∈ rows 0) (hc : RowCertificate r c) :
    actualRow N r ≤ (rootValue c.2.2:ℝ) := by
  obtain ⟨hz,hv,he,hw,hcap⟩ := hc
  have hs := row_primeChain 0 hr
  have hl := row_log_support 0 hr
  have hn' : (r.1.erase 67).Nodup := hs.1.erase 67
  have hp' : PrimeTable (r.1.erase 67) :=
    fun p h => hs.2 p (List.mem_of_mem_erase h)
  have hl' : ∀ p ∈ r.1.erase 67, p ∈ primes :=
    fun p h => hl p (List.mem_of_mem_erase h)
  have hm := actual_fee_le N (ownedQ N 1 0) r.1 hs.1 hs.2 hl c.1 hv
  have hd := actual_fee_le N {67} r.1 hs.1 hs.2 hl c.1 hv
  have hq := actual_fee_le N {67} (r.1.erase 67) hn' hp' hl' c.2.1 hw
  have hb : actualRow N r ≤ (rowRational r c:ℝ) := by
    by_cases hf : nonprincipal r.1.prod
    · rw [actualRow, rowRational, ite_eq_left hf, ite_eq_left hf]
      have hd' : (if 67 ∣ r.1.prod then meanFee N 0 0 {67} r.1.prod config else 0) ≤
          ((if 67 ∣ r.1.prod then squareValue r.1 c.1 else 0 : ℚ):ℝ) := by
        by_cases hdv : 67 ∣ r.1.prod
        · simpa only [ite_eq_left hdv] using hd
        · simp [hdv]
      have hq' : (if 67 ∣ r.1.prod ∧ nonprincipal (r.1.prod/67)
            then meanFee N 0 0 {67} (r.1.prod/67) config else 0) ≤
          ((if 67 ∣ r.1.prod ∧ nonprincipal (r.1.prod/67)
            then squareValue (r.1.erase 67) c.2.1 else 0 : ℚ):ℝ) := by
        by_cases h : 67 ∣ r.1.prod ∧ nonprincipal (r.1.prod/67)
        · simpa only [ite_eq_left h, he h.1] using hq
        · simp [h]
      have hh := add_le_add (add_le_add hm hd') hq'
      have hz' : (0:ℝ) ≤ (rowValue 0 r.2:ℝ) := by exact_mod_cast hz
      by_cases hexc : 67 ∣ r.1.prod ∧ nonprincipal (r.1.prod/67)
      · simpa only [combinedFee, Rat.cast_mul, Rat.cast_add, if_pos hexc] using
          mul_le_mul_of_nonneg_left hh hz'
      · simpa only [combinedFee, Rat.cast_mul, Rat.cast_add, if_neg hexc] using
          mul_le_mul_of_nonneg_left hh hz'
    · simp [actualRow, rowRational, hf]
  exact hb.trans (by exact_mod_cast hcap)

theorem rowSum_add (j : Fin 5) (g h : ℕ → ℝ) :
    rowSum j (fun f => g f + h f) = rowSum j g + rowSum j h := by
  rw [← sum_ledger_eq_rows (0:Fin 2), ← sum_ledger_eq_rows (0:Fin 2),
    ← sum_ledger_eq_rows (0:Fin 2)]
  simp only [mul_add, Finset.sum_add_distrib]

theorem actual_integral_le_rows (N : ℕ) :
    meanLedgerIntegral N 0 0 config ≤ ((rows 0).map (actualRow N)).sum := by
  have h := meanLedgerIntegral_le_uniformRows N 0 0 config
  simp only [sourceIndex_zero, ↓reduceIte] at h
  rw [← add_assoc, ← rowSum_add, ← rowSum_add] at h
  simp only [rowSum, literalRows, List.map_map] at h
  exact h

/-- A checked finite list controls the same literal rows, not a surrogate sum. -/
theorem checked_rows_le (N : ℕ) (rs : List (List ℕ × ℤ)) (cs : List (ℕ × ℕ × ℕ))
    (hc : List.Forall₂ RowCertificate rs cs)
    (hs : ∀ r ∈ rs, r ∈ rows 0) :
    (rs.map (actualRow N)).sum ≤ ((cs.map (fun c => rootValue c.2.2)).sum:ℝ) := by
  induction hc with
  | nil => simp
  | @cons r c rs cs hr hc ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    exact add_le_add (row_certificate_sound N r c (hs r (by simp)) hr)
      (ih (fun x hx => hs x (by simp [hx])))

end
end Section4Integration.Run1Q0SquareRows

import PrincipalCell2Contract
import PrincipalCell2G2Column

/-! A full ORIGINAL index2 group-2 bound. The original selected coefficient,
source mass, interval and y are kept. No bound on other groups is assumed here.
The accepted index1 table is used only after exact sieve/carrier identities. -/
namespace PrincipalCell2G2Actual
noncomputable section
open Real Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1OwnedGroups Section4Integration.Run1GroupedCharacters
open Section4Integration.RosserCharacterFoldCoprime
open TripleRun1ColumnAbel435 TripleRun1MaskedAbel435
open PrincipalCell2Contract
open scoped BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem q_left_exact : qLeft 2 2 = (567/64:ℚ) := by decide +kernel
private theorem q_right_exact : qRight 2 2 = (689/64:ℚ) := by decide +kernel

theorem columnCap_nonneg : 0 ≤ PrincipalCell2G2Column.columnUpper := by
  norm_num [PrincipalCell2G2Column.columnUpper]

/-- Actually bounds the original prime sum, not just a symbolic Abel number. -/
theorem actual_column_le {N q : ℕ} (hN : 0 < N)
    (ha : (346/8:ℝ) ≤ log (N:ℝ)) (hb : log (N:ℝ) ≤ 347/8)
    (hq : q ∈ ownedQ N 2 2) :
    actualColumn N 2 2 q ≤ (PrincipalCell2G2Column.columnUpper:ℝ)/(q:ℝ) := by
  have h := mem_ownedQ.mp hq
  have hl : (567/64:ℝ) ≤ log (q:ℝ) := by
    simpa only [q_left_exact, Rat.cast_div, Rat.cast_ofNat] using h.2.2.1.le
  have hu : log (q:ℝ) ≤ (689/64:ℝ) := by
    simpa only [q_right_exact, Rat.cast_div, Rat.cast_ofNat] using h.2.2.2
  exact (actual_column_le_maskedAbel 2 2 (n:=128) hN h.1.pos
    (by norm_num) ha hb hl hu).trans
    (div_le_div_of_nonneg_right (by
      convert PrincipalCell2G2Column.column_upper using 1 <;> norm_num) (Nat.cast_nonneg q))

theorem groupPrincipal_div_le {N : ℕ} (hN : 0 < N)
    (ha : (346/8:ℝ) ≤ log (N:ℝ)) (hb : log (N:ℝ) ≤ 347/8) :
    groupPrincipal N 2 2 / (N:ℝ) ≤
      (PrincipalCell2G2Column.columnUpper:ℝ) * retainedMass N 2 / 4 := by
  have hr : log (N:ℝ) ≤ (logRight 2:ℝ) := by
    simpa only [original_log_bounds.2, Rat.cast_div, Rat.cast_ofNat] using hb
  rw [groupPrincipal_div_eq_columns 2 2 hN hr]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold retainedMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  calc
    _ ≤ max 0 (retainedCoefficient (cost 2) true (capacity 2 2) []
        (selectedPrimes N 2 2) 1 q 1) * actualColumn N 2 2 q :=
      mul_le_mul_of_nonneg_right (le_max_right 0 _) (actualColumn_nonneg N 2 2 q)
    _ ≤ max 0 (retainedCoefficient (cost 2) true (capacity 2 2) []
        (selectedPrimes N 2 2) 1 q 1) *
        ((PrincipalCell2G2Column.columnUpper:ℝ)/(q:ℝ)) :=
      mul_le_mul_of_nonneg_left (actual_column_le hN ha hb hq) (le_max_left 0 _)
    _ = _ := by ring

def caseCap (d : Bool) : ℚ :=
  (1041/16) * PrincipalCell2G2Column.columnUpper *
    TripleRun1AllMassTable435.groupMassCap d 2

def fullCellCap : ℚ := caseCap false

theorem caseCap_exact (d : Bool) : caseCap d = fullCellCap := by
  cases d <;> decide +kernel

/-- Same N, same divisor case, and the entire original cell; no finite budget
hypothesis. The other actual groups remain separate; the old g4 certificate is not replayed. -/
theorem normalized_group_le_case {N : ℕ} (d : Bool)
    (hd : d = true ↔ 67 ∣ N) (hc : InCell (cell 2) N) :
    normalizedGroup N 2 ≤ (caseCap d:ℝ) := by
  have hw := (cell_contains_iff 2 N).mp hc
  have ha : (346/8:ℝ) ≤ log (N:ℝ) := by
    simpa only [original_log_bounds.1, Rat.cast_div, Rat.cast_ofNat] using hw.1
  have hb : log (N:ℝ) ≤ (347/8:ℝ) := by
    simpa only [original_log_bounds.2, Rat.cast_div, Rat.cast_ofNat] using hw.2
  have hN : 0 < N := by
    by_contra! hn
    have hz : N = 0 := by omega
    subst N
    norm_num at ha
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hE := eulerProduct_pos N (paperZ (cell 2))
  have hl := Real.log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (groupPrincipal_div_le hN ha hb)
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hl) hE.le)
  have hnorm : normalizedGroup N 2 ≤
      (3/2:ℝ) * log (N:ℝ) * (PrincipalCell2G2Column.columnUpper:ℝ) *
        (retainedMass N 2 / eulerProduct N (paperZ (cell 2))) := by
    unfold normalizedGroup
    rw [sourceMass_eq]
    convert h using 1 <;> field_simp <;> ring
  have hr : 0 ≤ (PrincipalCell2G2Column.columnUpper:ℝ) *
      (retainedMass N 2 / eulerProduct N (paperZ (cell 2))) :=
    mul_nonneg (by exact_mod_cast columnCap_nonneg)
      (div_nonneg (retainedMass_nonneg N 2) hE.le)
  calc
    _ ≤ (3/2:ℝ) * log (N:ℝ) * ((PrincipalCell2G2Column.columnUpper:ℝ) *
        (retainedMass N 2 / eulerProduct N (paperZ (cell 2)))) := by
      simpa only [mul_assoc] using hnorm
    _ ≤ (1041/16:ℝ) * ((PrincipalCell2G2Column.columnUpper:ℝ) *
        (retainedMass N 2 / eulerProduct N (paperZ (cell 2)))) :=
      mul_le_mul_of_nonneg_right (by linarith) hr
    _ ≤ (1041/16:ℝ) * ((PrincipalCell2G2Column.columnUpper:ℝ) *
        (TripleRun1AllMassTable435.groupMassCap d 2:ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (retained_group_ratio_le d 2 hd)
          (by exact_mod_cast columnCap_nonneg)) (by norm_num)
    _ = _ := by simp only [caseCap, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]; ring

theorem normalized_group_le {N : ℕ} (hc : InCell (cell 2) N) :
    normalizedGroup N 2 ≤ (fullCellCap:ℝ) := by
  by_cases h67 : 67 ∣ N
  · simpa only [caseCap_exact] using normalized_group_le_case true (by simp [h67]) hc
  · simpa only [caseCap_exact] using normalized_group_le_case false (by simp [h67]) hc


theorem fullCellCap_exact : fullCellCap = (126344015172261945725106271370339197918893/4000000000000000000000000000000000000000000:ℚ) := by decide +kernel

end
end PrincipalCell2G2Actual

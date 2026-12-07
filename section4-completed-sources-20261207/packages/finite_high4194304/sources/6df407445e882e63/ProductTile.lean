import FinitePrefix435.PilotPrimeProductBasis
import Section4.FiniteCertificateImport

/-!
Compressed Chen tiles with the PRIME bitmap on the small addend and certified
DISTINCT-SEMIPRIME anchors on the large addend. Numerical leaves must supply a
checked bounded prime pool, actual factor products, and the complete union mask.
No statement here asserts that any unspecified interval is covered.
-/
namespace Compression01
open SmallGoldbach PrimeCoverage Section4 Section4.FiniteImport

noncomputable def poolEntries : PrimeTree → List Nat
  | .empty => []
  | .node p l r => p :: (poolEntries l ++ poolEntries r)

private theorem contains_mem (t : PrimeTree) :
    ∀ p, t.contains p = true → p ∈ poolEntries t := by
  induction t with
  | empty => simp [PrimeTree.contains]
  | node key l r il ir =>
    intro p h
    by_cases he : p = key
    · subst p
      simp [poolEntries]
    · by_cases hl : p < key
      · have hm := il p (by simpa only [PrimeTree.contains, if_neg he, if_pos hl] using h)
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hm))
      · have hm := ir p (by simpa only [PrimeTree.contains, if_neg he, if_neg hl] using h)
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hm))

private theorem member_dvd_prod {p : Nat} {xs : List Nat} (hp : p ∈ xs) :
    p ∣ xs.prod := by
  induction xs with
  | nil => simp at hp
  | cons a xs ih =>
    rw [List.mem_cons] at hp
    rw [List.prod_cons]
    rcases hp with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

/-- The existing factorial basis pays for each bounded prime, without trusting
Python's prime search. The modular inverse is checked as exact natural arithmetic. -/
theorem prime_pool_from_basis {M d e : Nat} (t : PrimeTree)
    (basis : d.factorial ∣ M ^ e)
    (bounds : (poolEntries t).all (fun p => decide (1 < p ∧ p < (d + 1)^2)) = true)
    (inverse : Nat)
    (checked : M * inverse % (poolEntries t).prod = 1 % (poolEntries t).prod) :
    ∀ p, t.contains p = true → p.Prime := by
  have hM : Nat.Coprime M (poolEntries t).prod :=
    Nat.coprime_of_mul_modEq_one inverse checked
  have hf : Nat.Coprime d.factorial (poolEntries t).prod :=
    Nat.Coprime.coprime_dvd_left basis (hM.pow_left e)
  intro p hp
  have hm := contains_mem t p hp
  have hs := of_decide_eq_true ((List.all_eq_true.mp bounds) p hm)
  have hcp := Nat.Coprime.of_dvd_left (member_dvd_prod hm) hf.symm
  have hmin : d < p.minFac := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hcp
  by_contra hn
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hlow : (d + 1)^2 ≤ p.minFac^2 := Nat.pow_le_pow_left hmin 2
  omega

structure ProductAnchor where
  offset : Nat
  left : Nat
  right : Nat

/-- Both factors, their distinctness, and the actual large product are checked. -/
def anchorOK (pool : PrimeTree) (a : Nat) (row : ProductAnchor) : Bool :=
  (pool.contains row.left && pool.contains row.right) &&
    decide (row.left ≠ row.right ∧ a + 2 * row.offset = row.left * row.right)

private theorem translated_bit_witness (bits : Nat) (ss : List Nat) (j : Nat)
    (h : (translates bits ss).testBit j = true) :
    ∃ s ∈ ss, s ≤ j ∧ bits.testBit (j - s) = true := by
  induction ss with
  | nil => simp [translates] at h
  | cons s rest ih =>
    rw [translates, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨s, List.mem_cons_self, h.1, h.2⟩
    · obtain ⟨u, hu, hj⟩ := ih h
      exact ⟨u, List.mem_cons_of_mem _ hu, hj⟩

/-- A reusable compressed family rule; the leaf discharges every certificate
input. One product anchor serves every set bit in the shared prime bitmap. -/
theorem checked_product_tile {bits a skip width : Nat} (pool : PrimeTree)
    (rows : List ProductAnchor)
    (hs : PrimeBitmap 3 bits)
    (hp : ∀ p, pool.contains p = true → p.Prime)
    (ha : rows.all (anchorOK pool a) = true)
    (hc : ((translates bits (rows.map ProductAnchor.offset) >>> skip) &&&
      (2 ^ width - 1)) = 2 ^ width - 1) :
    ∀ j < width, HasRepresentation (3 + a + 2 * skip + 2 * j) := by
  intro j hj
  have ht := congrArg (fun v : Nat => v.testBit j) hc
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at ht
  simp only [hj, decide_true, Bool.and_true, Nat.testBit_shiftRight] at ht
  obtain ⟨s, hmem, hle, hb⟩ := translated_bit_witness _ _ _ ht
  obtain ⟨row, hrow, heq⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp ha) row hrow
  simp only [anchorOK, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hprod : a + 2 * s = row.left * row.right := by
    simpa only [heq] using hcheck.2.2
  have hw : (ChenWitness.semiprime (3 + 2 * (skip + j - s)) row.left row.right).Valid
      (3 + a + 2 * skip + 2 * j) :=
    ⟨hs _ hb, hp _ hcheck.1.1, hp _ hcheck.1.2, hcheck.2.1, by omega⟩
  exact hw.representation

#print axioms checked_product_tile
#print axioms prime_pool_from_basis
end Compression01

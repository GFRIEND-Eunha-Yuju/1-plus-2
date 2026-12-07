import Compression01.High4194304
import CompressionFamily02.Affine

/-!
A factored finite family, not another contiguous tile.  The two prime axes reuse
WideSource22; the multiplier reuses the already checked product-anchor pool.
Membership is quotient/remainder lookup, without a target-sized fullmask.
No claim that this sparse family exhausts the original finite gap is made.
-/
namespace CompressionFamily02
open SmallGoldbach Section4 Section4.FiniteImport

/-- Each seed contains its actual certified bit, not an assumed prime oracle. -/
def Seed := {i : Nat // i < 4197491 ∧ WideSource22.bits.testBit i = true}

def target (s : Seed × Seed) : Nat :=
  (3 + 2 * s.1.val) + 418737644993 * (3 + 2 * s.2.val)

private theorem multiplier_prime : Nat.Prime 418737644993 :=
  Compression01.High4194304.pool_primes _ (by decide +kernel)

/-- A complete family theorem on the actual finite Cartesian seed domain.
There are no unpaid primality, product-anchor, or target-mask hypotheses. -/
theorem represented (s : Seed × Seed) : HasRepresentation (target s) := by
  have hp := WideSource22.certifiedSource s.1.val s.1.property.2
  have hr := WideSource22.certifiedSource s.2.val s.2.property.2
  have hw : (ChenWitness.semiprime (3 + 2 * s.1.val) 418737644993
      (3 + 2 * s.2.val)).Valid (target s) :=
    ⟨hp, multiplier_prime, hr, Arithmetic.distinct s.2.property.1, rfl⟩
  exact hw.representation

/-- All represented targets lie strictly inside the ORIGINAL gap's integer
bounds; this is NOT a new real-exponential endpoint theorem. -/
theorem in_original_gap (s : Seed × Seed) :
    Even (target s) ∧ 564386325504 < target s ∧
      target s ≤ 3988711817860855822 := by
  exact Arithmetic.range s.1.property.1 s.2.property.1

/-- Q is larger than every small prime, so the Cartesian family has no
collisions. Cardinality is the square of the actual seed cardinality. -/
theorem target_injective : Function.Injective target := by
  intro a b hab
  have h := Arithmetic.injective a.1.property.1 b.1.property.1 hab
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

/-- Finite odd-prime-axis membership. The explicit bound prevents ambiguous
out-of-range encodings, even if the imported bitmap were later extended. -/
def axis (p : Nat) : Bool :=
  decide (3 ≤ p ∧ p ≤ 8394983 ∧ p % 2 = 1) &&
    WideSource22.bits.testBit ((p - 3) / 2)

/-- Factored target selector. Its storage is two references to one old bitmap,
not one bit per integer of the approximately 3.5e18-wide target span. -/
def selected (N : Nat) : Bool := axis (N % 418737644993) && axis (N / 418737644993)

private theorem axis_seed {p : Nat} (h : axis p = true) :
    ∃ s : Seed, 3 + 2 * s.val = p := by
  simp only [axis, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd := Arithmetic.decode h.1
  exact ⟨⟨(p - 3) / 2, hd.1, h.2⟩, hd.2⟩

/-- Every positive membership result pays the actual HasRepresentation target.
The finite-gap universal selection obligation is intentionally not asserted. -/
theorem selected_sound {N : Nat} (h : selected N = true) : HasRepresentation N := by
  simp only [selected, Bool.and_eq_true] at h
  obtain ⟨a, ha⟩ := axis_seed h.1
  obtain ⟨b, hb⟩ := axis_seed h.2
  have he : target (a, b) = N := by
    simp only [target]
    rw [ha, hb]
    exact Nat.mod_add_div N 418737644993
  exact he ▸ represented (a, b)

/-- No generated family member is omitted by the executable selector. -/
theorem selected_complete (s : Seed × Seed) : selected (target s) = true := by
  have he := Arithmetic.quotient_remainder (j := s.2.val) s.1.property.1
  have ha := Arithmetic.encode s.1.property.1
  have hb := Arithmetic.encode s.2.property.1
  change axis ((3 + 2 * s.1.val + 418737644993 * (3 + 2 * s.2.val)) % 418737644993) &&
    axis ((3 + 2 * s.1.val + 418737644993 * (3 + 2 * s.2.val)) / 418737644993) = true
  rw [he.1, he.2]
  simp only [Bool.and_eq_true, axis, decide_eq_true_eq, ha.2, hb.2]
  exact ⟨⟨ha.1, s.1.property.2⟩, ⟨hb.1, s.2.property.2⟩⟩

/-- This concrete target in the original gap is not selected: the family is
proved useful but cannot be mistaken for the missing full coverage proof. -/
theorem not_full_gap : selected 3988711817860855822 = false := by decide +kernel

/-- Exact original tile scale, with a nonempty final partial tile. -/
theorem original_tile_scale :
    1994355626737265159 = 475491434749 * 4194304 + 3795463 ∧
    0 < (3795463 : Nat) ∧ 3795463 < 4194304 := by decide +kernel

#print axioms represented
#print axioms in_original_gap
#print axioms target_injective
#print axioms selected_sound
#print axioms selected_complete
#print axioms not_full_gap
#print axioms original_tile_scale
end CompressionFamily02

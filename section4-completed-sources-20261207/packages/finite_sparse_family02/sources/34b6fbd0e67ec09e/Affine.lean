import Compression01.ProductTile

namespace CompressionFamily02.Arithmetic

theorem distinct {j : Nat} (hj : j < 4197491) :
    (418737644993 : Nat) ≠ 3 + 2 * j := by omega

theorem range {i j : Nat} (hi : i < 4197491) (hj : j < 4197491) :
    Even ((3 + 2 * i) + 418737644993 * (3 + 2 * j)) ∧
      564386325504 < (3 + 2 * i) + 418737644993 * (3 + 2 * j) ∧
      (3 + 2 * i) + 418737644993 * (3 + 2 * j) ≤ 3988711817860855822 := by
  constructor
  · exact ⟨628106467491 + i + 418737644993 * j, by omega⟩
  · omega

theorem injective {i j k l : Nat} (hi : i < 4197491) (hk : k < 4197491)
    (h : (3 + 2 * i) + 418737644993 * (3 + 2 * j) =
      (3 + 2 * k) + 418737644993 * (3 + 2 * l)) : i = k ∧ j = l := by
  omega

theorem decode {p : Nat} (hp : 3 ≤ p ∧ p ≤ 8394983 ∧ p % 2 = 1) :
    (p - 3) / 2 < 4197491 ∧ 3 + 2 * ((p - 3) / 2) = p := by omega

theorem encode {i : Nat} (hi : i < 4197491) :
    (3 ≤ 3 + 2 * i ∧ 3 + 2 * i ≤ 8394983 ∧ (3 + 2 * i) % 2 = 1) ∧
    ((3 + 2 * i) - 3) / 2 = i := by omega

theorem quotient_remainder {i j : Nat} (hi : i < 4197491) :
    ((3 + 2 * i) + 418737644993 * (3 + 2 * j)) % 418737644993 = 3 + 2 * i ∧
    ((3 + 2 * i) + 418737644993 * (3 + 2 * j)) / 418737644993 = 3 + 2 * j := by
  omega

#print axioms distinct
#print axioms range
#print axioms injective
#print axioms decode
#print axioms encode
#print axioms quotient_remainder
end CompressionFamily02.Arithmetic

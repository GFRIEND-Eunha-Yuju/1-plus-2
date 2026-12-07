import FinitePrefix435.ProductPrefix564386325504
import FinitePrefix435.ProductNext564386325506
import Section4.FiniteCover

namespace SmallGoldbach.ProductPrefix564394714112

/-- Join the previously certified closed prefix and its next even interval. -/
theorem binaryGoldbachUpTo :
    ∀ n : Nat, Even n → 4 ≤ n → n ≤ 564394714112 →
      ∃ p q : Nat, p.Prime ∧ q.Prime ∧ p + q = n := by
  intro n he h4 hn
  by_cases hsmall : n ≤ 564386325504
  · exact ProductPrefix564386325504.binaryGoldbachUpTo n he h4 hsmall
  · obtain ⟨k, hk⟩ := he
    exact ProductNext564386325506.covered n (by omega) (by omega) (by omega)

end SmallGoldbach.ProductPrefix564394714112

namespace Section4.FiniteImport

theorem binaryGoldbachThrough_564394714112 :
    BinaryGoldbachThrough 564394714112 := by
  intro N he h4 hB
  obtain ⟨p, q, hp, hq, hsum⟩ :=
    SmallGoldbach.ProductPrefix564394714112.binaryGoldbachUpTo N he h4 hB
  exact ⟨p, q, hp, hq, hsum.symm⟩

theorem finiteChenThrough_564394714112 :
    FiniteChenThrough 564394714112 :=
  binaryGoldbachThrough_implies_finiteChen binaryGoldbachThrough_564394714112

end Section4.FiniteImport

#print axioms SmallGoldbach.ProductPrefix564394714112.binaryGoldbachUpTo
#print axioms Section4.FiniteImport.binaryGoldbachThrough_564394714112
#print axioms Section4.FiniteImport.finiteChenThrough_564394714112

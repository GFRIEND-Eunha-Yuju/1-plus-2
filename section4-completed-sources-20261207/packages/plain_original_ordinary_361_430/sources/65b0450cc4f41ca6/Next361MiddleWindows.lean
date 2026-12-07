import Section4.PlainMiddleWindows
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
namespace Section4.Next361MiddleWindows
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical PlainMiddleWindows
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
def windowSum (N z a b : ℕ) : ℝ :=
  ∑ r ∈ primeWindow a b, siftedA true N (Real.exp ((z:ℝ)/8)) r/(2*normalizingMass true N (Real.exp ((z:ℝ)/8)))
lemma window_sum_split (N z a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    windowSum N z a c = windowSum N z a b+windowSum N z b c := by
  have hab' : ⌊Real.exp ((a:ℝ)/8)⌋₊ ≤ ⌊Real.exp ((b:ℝ)/8)⌋₊ :=
    Nat.floor_le_floor (Real.exp_le_exp.mpr (by exact_mod_cast (div_le_div_of_nonneg_right (show (a:ℝ) ≤ b by exact_mod_cast hab) (by norm_num : (0:ℝ) ≤ 8))))
  have hbc' : ⌊Real.exp ((b:ℝ)/8)⌋₊ ≤ ⌊Real.exp ((c:ℝ)/8)⌋₊ :=
    Nat.floor_le_floor (Real.exp_le_exp.mpr (by exact_mod_cast (div_le_div_of_nonneg_right (show (b:ℝ) ≤ c by exact_mod_cast hbc) (by norm_num : (0:ℝ) ≤ 8))))
  have heq : primeWindow a c = primeWindow a b ∪ primeWindow b c := by
    ext r
    simp only [primeWindow,Finset.mem_filter,Finset.mem_Ioc,Finset.mem_union]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩
      by_cases h : r ≤ ⌊Real.exp ((b:ℝ)/8)⌋₊
      · exact Or.inl ⟨⟨hl,h⟩,hp⟩
      · exact Or.inr ⟨⟨by omega,hu⟩,hp⟩
    · rintro (⟨⟨hl,hu⟩,hp⟩|⟨⟨hl,hu⟩,hp⟩) <;> exact ⟨⟨by omega,by omega⟩,hp⟩
  have hd : Disjoint (primeWindow a b) (primeWindow b c) := by
    apply Finset.disjoint_left.mpr
    intro r h1 h2
    have h1' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  unfold windowSum
  rw [heq,Finset.sum_union hd]

lemma source_middle_le_window {N : ℕ} (z y : ℕ) (hN : 0 < N) :
    OrdinaryLowerParametric.middleDebit true N (Real.exp ((z:ℝ)/8)) (Real.exp ((y:ℝ)/8)) /
      normalizingMass true N (Real.exp ((z:ℝ)/8)) ≤ windowSum N z z y := by
  let S := ChenSections.LowerCounting.sievePrimes N (Real.exp ((z:ℝ)/8)) (fun q => (q:ℝ) ≤ Real.exp ((y:ℝ)/8))
  have hs : S ⊆ primeWindow z y := by
    intro r hr
    obtain ⟨_,hp,hl,hu⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_,?_⟩,hp⟩
    · apply (Nat.floor_lt (Real.exp_pos _).le).mpr
      exact hl
    · exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hu
  have hm := normalizingMass_pos true hN (Real.exp ((z:ℝ)/8))
  have hn (r : ℕ) : 0 ≤ siftedA true N (Real.exp ((z:ℝ)/8)) r := by
    rw [siftedA_eq_source_sum]
    apply Finset.sum_nonneg
    intro t ht
    split
    · exact sourceWeight_nonneg true (Finset.mem_filter.mp ht).1
    · exact le_rfl
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => siftedA true N (Real.exp ((z:ℝ)/8)) r/(2*normalizingMass true N (Real.exp ((z:ℝ)/8)))) hs
    (fun r _ _ => div_nonneg (hn r) (by positivity))
  convert hh using 1 <;> simp only [OrdinaryLowerParametric.middleDebit,windowSum,← Finset.sum_div,S] <;> ring

end
end Section4.Next361MiddleWindows

#print axioms Section4.Next361MiddleWindows.source_middle_le_window

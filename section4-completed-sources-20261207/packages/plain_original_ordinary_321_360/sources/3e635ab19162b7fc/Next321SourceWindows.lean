import Section4.Next318MiddleWindows
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next321SourceWindows
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical PlainMiddleWindows Next318MiddleSource
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next318MiddleWindows
lemma source_middle_le_window {N : ℕ} (hN : 0 < N) (y : ℕ) :
    OrdinaryLowerParametric.middleDebit true N sourceZ (Real.exp ((y:ℝ)/8)) /
      normalizingMass true N sourceZ ≤ Next318MiddleWindows.windowSum N 46 y := by
  let S := ChenSections.LowerCounting.sievePrimes N sourceZ (fun q => (q:ℝ) ≤ Real.exp ((y:ℝ)/8))
  have hs : S ⊆ primeWindow 46 y := by
    intro r hr
    obtain ⟨_,hp,hl,hu⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_,?_⟩,hp⟩
    · apply (Nat.floor_lt (Real.exp_pos _).le).mpr
      convert hl using 1 <;> norm_num [sourceZ]
    · exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hu
  have hm := normalizingMass_pos true hN sourceZ
  have hn (r : ℕ) : 0 ≤ siftedA true N sourceZ r := by
    rw [siftedA_eq_source_sum]
    apply Finset.sum_nonneg
    intro t ht
    split
    · exact sourceWeight_nonneg true (Finset.mem_filter.mp ht).1
    · exact le_rfl
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => siftedA true N sourceZ r/(2*normalizingMass true N sourceZ)) hs
    (fun r _ _ => div_nonneg (hn r) (by positivity))
  convert hh using 1 <;> simp only [OrdinaryLowerParametric.middleDebit,Next318MiddleWindows.windowSum,← Finset.sum_div,S] <;> ring

end
end Section4.Next321SourceWindows

import Section4Integration.RunTwoZ74ActualAlgebra

/-! Exact early/late partition at genuine z74, including every correction. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoZ74Middle
open Section4 ChenSections OrdinaryProgressions OrdinaryCorrections
open Section4.RunOneMiddlePartition
open Section4.RunOnePrunedSource (primeBin)
open RunTwoZ74ActualAlgebra
open scoped BigOperators Classical
noncomputable section
def earlyPrimes (N : ℕ) : Finset ℕ :=
  LowerCounting.sievePrimes N newZ (fun q => (q:ℝ) ≤ Real.exp (207/16))

def middlePrimes (N top : ℕ) : Finset ℕ :=
  LowerCounting.sievePrimes N newZ (fun q => (q:ℝ) ≤ cutoff top)

theorem middlePrimes_eq_union (N top : ℕ) (ht : 207 ≤ top) :
    middlePrimes N top = earlyPrimes N ∪ sourceLatePrimes N top := by
  have hlow : newZ ≤ Real.exp (207/16) := by
    apply Real.exp_le_exp.mpr
    norm_num
  have hupp : Real.exp (207/16) ≤ cutoff top := by
    apply Real.exp_le_exp.mpr
    have htR : (207:ℝ) ≤ top := by exact_mod_cast ht
    linarith
  ext q
  rw [Finset.mem_union]
  constructor
  · intro h
    obtain ⟨hq,hp,hz,hy⟩ := Finset.mem_filter.mp h
    by_cases hs : (q:ℝ) ≤ Real.exp (207/16)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hq,hp,hz,hs⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hq,hp,lt_of_not_ge hs,hy⟩)
  · rintro (he | hl)
    · obtain ⟨hq,hp,hz,hs⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hq,hp,hz,hs.trans hupp⟩
    · obtain ⟨hq,hp,hs,hy⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨hq,hp,hlow.trans_lt hs,hy⟩

theorem early_late_disjoint (N top : ℕ) :
    Disjoint (earlyPrimes N) (sourceLatePrimes N top) := by
  apply Finset.disjoint_left.mpr
  intro q he hl
  exact (not_lt_of_ge (Finset.mem_filter.mp he).2.2.2) (Finset.mem_filter.mp hl).2.2.1

theorem middle_sum_le (N top : ℕ) (ht : 207 ≤ top) :
    (∑ q ∈ middlePrimes N top, siftedA true N newZ q) ≤
      (∑ q ∈ earlyPrimes N, siftedA true N newZ q) +
      ∑ j ∈ lateBins top, ∑ q ∈ primeBin top j, siftedA true N oldZ q := by
  rw [middlePrimes_eq_union N top ht,Finset.sum_union (early_late_disjoint N top)]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ q ∈ sourceLatePrimes N top, siftedA true N oldZ q :=
      Finset.sum_le_sum (fun q _ => RunTwoZ69ActualAlgebra.siftedA_antitone true N q oldZ_le_newZ)
    _ ≤ ∑ q ∈ latePrimes top, siftedA true N oldZ q :=
      Finset.sum_le_sum_of_subset_of_nonneg (sourceLatePrimes_subset N top)
        (fun q _ _ => PrunedLatePartition.siftedA_nonneg true N oldZ q)
    _ = _ := sum_latePrimes top (fun q => siftedA true N oldZ q)

end
end Section4Integration.RunTwoZ74Middle

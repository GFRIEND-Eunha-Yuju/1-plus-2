import Section4Integration.LinearProductionCountFast
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
namespace Section4Integration.HighRange04
open scoped BigOperators
open Section4.FiniteRosser Section4.RosserMultiBin Section4.RosserBinGap
open Section4Integration.Linear80BinCount
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteFast
open Section4Integration.LinearProductionCountTable Section4Integration.LinearProductionCountFast
noncomputable section

/-- Preserve the accepted core literally; only the new capacity band is owned. -/
def splice (n : ℕ) (core tail : Row) : Row := .branch (n+1) core tail

lemma splice_value (n k : ℕ) (hk : k ≤ n) (u l ut lt : Row) (b : Bool) :
    value (splice n u ut) (splice n l lt) b k = value u l b k := by
  have h : k < n+1 := by omega
  have hb : (n+1).ble k = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have hn := Nat.le_of_ble_eq_true he
    omega
  cases b <;> simp [value, splice, Lean.RArray.get, hb]

lemma splice_raw (n cap k : ℕ) (hn : n ≤ cap) (hk : k ≤ n)
    (u l ut lt : Row) (b : Bool) :
    rawGet cap (splice n u ut) (splice n l lt) b k = rawGet n u l b k := by
  have h : k < n+1 := by omega
  have hc : k < cap+1 := by omega
  simp only [rawGet, h, hc, ite_true, splice_value n k hk]

structure CountCoreCompatible (n j : ℕ) (d e : BinData) : Prop where
  degree_le : d.degree ≤ e.degree
  cutoff : d.degree = e.degree ∨ n < (d.degree+1)*j
  coefficients : ∀ r, r ≤ d.degree → e.coeff r = d.coeff r

/-- Enlarging the table cannot change its old core. Extra coefficients are
outside the old capacity, rather than being assumed zero. -/
lemma fastCount_splice_core (n cap j k : ℕ) (hn : n ≤ cap) (hk : k ≤ n)
    (S : ℤ) (d e : BinData) (hcompat : CountCoreCompatible n j d e)
    (u l ut lt : Row) (b : Bool) :
    fastCount cap S j e (splice n u ut) (splice n l lt) b k =
      fastCount n S j d u l b k := by
  unfold fastCount
  rw [rangeSum_eq, rangeSum_eq]
  calc
    _ = ∑ r ∈ Finset.range (d.degree+1),
        countTerm cap S j e (splice n u ut) (splice n l lt) b k r := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hcompat.degree_le 1))
      intro r hr he
      have hrd : d.degree < r := by
        simp only [Finset.mem_range] at he
        omega
      have hre : r ≤ e.degree := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hr
      have hcut : n < r*j := by
        rcases hcompat.cutoff with h | h
        · omega
        · exact h.trans_le (Nat.mul_le_mul_right j (by omega))
      have hspent : r*j ≤ (if r=0 then 0 else sourceMinCapacity b r j) := by
        have hh := spent_le_required b r j
        rw [requiredCapacity_eq_sourceMinCapacity b r j (by omega)] at hh
        simpa only [if_neg (show r ≠ 0 by omega)] using hh
      have hno : ¬(if r=0 then 0 else sourceMinCapacity b r j) ≤ k := by omega
      simp only [countTerm, if_neg hno]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrd : r ≤ d.degree := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hr
      unfold countTerm
      rw [hcompat.coefficients r hrd, splice_raw n cap (k-r*j) hn (by omega)]

/-- Only new entries are computed; the accepted core proof is reused. -/
def countBandCheck (n cap : ℕ) (S : ℤ) (j : ℕ) (e : BinData)
    (u l v w : Row) (b : Bool) : Bool :=
  (List.range (cap-n)).all fun t =>
    decide (fastCount cap S j e u l b (n+1+t) = value v w b (n+1+t))

theorem count_splice_sound (n cap j : ℕ) (hn : n ≤ cap) (S : ℤ)
    (d e : BinData) (hcompat : CountCoreCompatible n j d e)
    (u l v w ut lt vt wt : Row)
    (hold : countStep n S j d (table n u l) = table n v w)
    (hu : countBandCheck n cap S j e (splice n u ut) (splice n l lt)
      (splice n v vt) (splice n w wt) true = true)
    (hl : countBandCheck n cap S j e (splice n u ut) (splice n l lt)
      (splice n v vt) (splice n w wt) false = true) :
    countStep cap S j e (table cap (splice n u ut) (splice n l lt)) =
      table cap (splice n v vt) (splice n w wt) := by
  funext b k
  change Section4Integration.LinearProductionScaledCount.roundedCount j e.degree S e.coeff
      (extendTable (table cap (splice n u ut) (splice n l lt))) b k =
    value (splice n v vt) (splice n w wt) b k
  rw [← fastCount_eq]
  change fastCount cap S j e (splice n u ut) (splice n l lt) b k =
    value (splice n v vt) (splice n w wt) b k
  · by_cases hk : (k:ℕ) ≤ n
    · rw [fastCount_splice_core n cap j k hn hk S d e hcompat,
        splice_value n k hk]
      have h := congrFun (congrFun hold b) ⟨k,by omega⟩
      simpa only [countStep, ← fastCount_eq, table] using h
    · have hb : countBandCheck n cap S j e (splice n u ut) (splice n l lt)
          (splice n v vt) (splice n w wt) b = true := by cases b <;> assumption
      have ht : (k:ℕ)-(n+1) < cap-n := by omega
      have he := of_decide_eq_true (List.all_eq_true.mp hb _ (List.mem_range.mpr ht))
      have hid : n+1+((k:ℕ)-(n+1)) = (k:ℕ) := by omega
      simpa only [hid] using he

end
end Section4Integration.HighRange04

import Section4Integration.FirstCellPrimeLogRational
import Section4.PrunedSelectedPrimeBindings

/-! Exact source cutoff81 prime/cost support. Only the eighteen new prime
logarithms above67 and the boundary163 are numerically checked here. The old
prime logarithms and log-cost bindings are imported unchanged. Decimal
literals are candidates until the kernel checks `high_checked`. -/
namespace Section4Integration.Run8PrimeSupport
open Section4.RosserLogBins Section4Integration.RationalPlateauCap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

def highPrimes : List ℕ := [157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71]
def primes81 : List ℕ := highPrimes ++ Section4.PrunedSelectedPrimeBindings.primes68

def tableCost : ℕ → ℕ
  | 157 => 81
  | 151 => 81
  | 149 => 81
  | 139 => 79
  | 137 => 79
  | 131 => 79
  | 127 => 78
  | 113 => 76
  | 109 => 76
  | 107 => 75
  | 103 => 75
  | 101 => 74
  | 97 => 74
  | 89 => 72
  | 83 => 71
  | 79 => 70
  | 73 => 69
  | 71 => 69
  | p => Section4.PrunedSelectedPrimeBindings.tableCost p

def highLogUpper (p : ℕ) : ℚ :=
  (match p with
  | 157 => 5056245810
  | 151 => 5017279841
  | 149 => 5003946310
  | 139 => 4934473938
  | 137 => 4919980930
  | 131 => 4875197328
  | 127 => 4844187091
  | 113 => 4727387823
  | 109 => 4691347887
  | 107 => 4672828839
  | 103 => 4634728993
  | 101 => 4615120521
  | 97 => 4574710983
  | 89 => 4488636374
  | 83 => 4418840612
  | 79 => 4369447857
  | 73 => 4290459446
  | 71 => 4262679882
  | _ => 0) / 1000000000

def primeLogUpper (p : ℕ) : ℚ :=
  if p ∈ highPrimes then highLogUpper p else FirstCellPrimeLogRational.primeLogUpper p

private theorem high_checked : ∀ p ∈ highPrimes,
    0 < tableCost p ∧ (logarithmData (p:ℚ)).valid = true ∧
    ((tableCost p:ℚ)-1)/16 < (logarithmData (p:ℚ)).lo ∧
    (logarithmData (p:ℚ)).hi < (tableCost p:ℚ)/16 ∧
    (logarithmData (p:ℚ)).hi ≤ highLogUpper p := by decide +kernel

private theorem old_costs : ∀ p ∈ Section4.PrunedSelectedPrimeBindings.primes68,
    tableCost p = Section4.PrunedSelectedPrimeBindings.tableCost p := by decide +kernel

private theorem old_support : ∀ p ∈ Section4.PrunedSelectedPrimeBindings.primes68,
    p ∈ FirstCellPrimeLogRational.primes := by decide +kernel

private theorem high_disjoint : ∀ p ∈ Section4.PrunedSelectedPrimeBindings.primes68,
    p ∉ highPrimes := by decide +kernel

/-- Exact ceil(log(p)/(1/16)), including the newly selected primes. -/
theorem logCost_eq_tableCost (p : ℕ) (hp : p ∈ primes81) :
    logCost (1/16) p = tableCost p := by
  rcases List.mem_append.mp hp with hp | hp
  · have hc := high_checked p hp
    have hs := logarithmData_sound (p:ℚ) hc.2.1
    apply Section4.PrunedSelectedPrimeBindings.logCost_of_strict_grid p (tableCost p) hc.1
    have hlo : (((tableCost p:ℝ)-1)/16) < ((logarithmData (p:ℚ)).lo:ℝ) := by
      exact_mod_cast hc.2.2.1
    have hhi : ((logarithmData (p:ℚ)).hi:ℝ) < (tableCost p:ℝ)/16 := by
      have hr : ((logarithmData (p:ℚ)).hi:ℝ) < (((tableCost p:ℚ)/16:ℚ):ℝ) :=
        Rat.cast_lt.mpr hc.2.2.2.1
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hr
    simp only [Rat.cast_natCast] at hs
    exact ⟨hlo.trans_le hs.1, hs.2.trans_lt hhi⟩
  · rw [old_costs p hp]
    exact Section4.PrunedSelectedPrimeBindings.logCost_eq_tableCost p hp

theorem log_prime_le (p : ℕ) (hp : p ∈ primes81) :
    Real.log (p:ℝ) ≤ (primeLogUpper p:ℝ) := by
  rcases List.mem_append.mp hp with hp | hp
  · have hc := high_checked p hp
    have hs := logarithmData_sound (p:ℚ) hc.2.1
    have hu : ((logarithmData (p:ℚ)).hi:ℝ) ≤ (highLogUpper p:ℝ) := by
      exact_mod_cast hc.2.2.2.2
    simpa only [primeLogUpper, if_pos hp, Rat.cast_natCast] using hs.2.trans hu
  · simpa only [primeLogUpper, if_neg (high_disjoint p hp)] using
      FirstCellPrimeLogRational.log_prime_le p (old_support p hp)

private theorem classified : ∀ p : Fin 163,
    p.val ∈ primes81 ↔ p.val.Prime ∧ 3 ≤ p.val := by decide +kernel

private theorem table_max : ∀ p ∈ primes81, p ≤ 157 := by decide +kernel

private theorem boundary_checked : (logarithmData (163:ℚ)).valid = true ∧
    (81:ℚ)/16 < (logarithmData (163:ℚ)).lo := by decide +kernel

private theorem exp_bounds : (157:ℝ) < Real.exp (81/16) ∧
    Real.exp (81/16) < (163:ℝ) := by
  have h157 := high_checked 157 (by decide)
  have hs157 := logarithmData_sound (157:ℚ) h157.2.1
  have hu157 : ((logarithmData (157:ℚ)).hi:ℝ) < (81:ℝ)/16 := by
    have hc := h157.2.2.2.1
    norm_num only [tableCost] at hc
    have hr : ((logarithmData (157:ℚ)).hi:ℝ) < (((81:ℚ)/16:ℚ):ℝ) :=
      Rat.cast_lt.mpr hc
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hr
  have hs163 := logarithmData_sound (163:ℚ) boundary_checked.1
  have hl163 : (81:ℝ)/16 < ((logarithmData (163:ℚ)).lo:ℝ) := by
    have hr : (((81:ℚ)/16:ℚ):ℝ) < ((logarithmData (163:ℚ)).lo:ℝ) :=
      Rat.cast_lt.mpr boundary_checked.2
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hr
  norm_num only [Rat.cast_ofNat] at hs157 hs163
  constructor
  · have h := Real.exp_lt_exp.mpr (hs157.2.trans_lt hu157)
    simpa only [Real.exp_log (by norm_num : (0:ℝ)<157)] using h
  · have h := Real.exp_lt_exp.mpr (hl163.trans_le hs163.1)
    simpa only [Real.exp_log (by norm_num : (0:ℝ)<163)] using h

/-- Full enumeration and order, not a substituted cutoff or a partial support. -/
theorem completeOddPrimes_81 : completeOddPrimes (1/16) 81 = primes81 := by
  apply (completeOddPrimes_decreasing (1/16) 81).eq_of_mem_iff
    (by decide : primes81.Pairwise (· > ·))
  intro p
  rw [mem_completeOddPrimes]
  have he : Real.exp ((1/16:ℝ)*(81:ℕ)) = Real.exp (81/16) := by congr 1; norm_num
  rw [he]
  constructor
  · rintro ⟨hp,h3,hb⟩
    have hn : p < 163 := by exact_mod_cast hb.trans_lt exp_bounds.2
    exact (classified ⟨p,hn⟩).mpr ⟨hp,h3⟩
  · intro hp
    have hm := table_max p hp
    have hn : p < 163 := by omega
    obtain ⟨hprime,h3⟩ := (classified ⟨p,hn⟩).mp hp
    refine ⟨hprime,h3,?_⟩
    exact (show (p:ℝ) ≤ 157 by exact_mod_cast hm).trans exp_bounds.1.le

theorem prime_pos (p : ℕ) (hp : p ∈ primes81) : 0 < p := by
  have hm := table_max p hp
  exact ((classified ⟨p,by omega⟩).mp hp).1.pos

theorem prod_pos (ds : List ℕ) (hds : ∀ p ∈ ds, p ∈ primes81) : 0 < ds.prod := by
  induction ds with
  | nil => simp
  | cons p ds ih =>
    exact Nat.mul_pos (prime_pos p (hds p (by simp)))
      (ih (fun q hq => hds q (by simp [hq])))

/-- Product logarithms with all occurrences retained. -/
theorem log_prod_le (ds : List ℕ) (hds : ∀ p ∈ ds, p ∈ primes81) :
    Real.log (ds.prod:ℝ) ≤ ((ds.map primeLogUpper).sum:ℝ) := by
  induction ds with
  | nil => simp
  | cons p ds ih =>
    have hp := hds p (by simp)
    have ht : ∀ q ∈ ds, q ∈ primes81 := fun q hq => hds q (by simp [hq])
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast (prime_pos p hp).ne'
    have ht0 : (ds.prod:ℝ) ≠ 0 := by exact_mod_cast (prod_pos ds ht).ne'
    calc
      Real.log ((p::ds).prod:ℝ) = Real.log (p:ℝ)+Real.log (ds.prod:ℝ) := by
        simp only [List.prod_cons, Nat.cast_mul]
        exact Real.log_mul hp0 ht0
      _ ≤ (primeLogUpper p:ℝ)+((ds.map primeLogUpper).sum:ℝ) :=
        add_le_add (log_prime_le p hp) (ih ht)
      _ = _ := by simp

end Section4Integration.Run8PrimeSupport

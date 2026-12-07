import Section4.PlainOrdinaryDomain1764

/-! Scale-sensitive actual middle bounds. The frozen source, signed-character
rows, Euler lower bound, input deletion and every prime are retained. Only the
lower bound for sqrt N is a parameter here; the numerical consumer proves it.
No imported module is rebuilt by this extension. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddleScaled
open scoped BigOperators Classical
open FiniteRosser RosserArithmetic RosserLogBins RosserDensityGap
open OrdinaryLowerSelection OrdinaryLowerParametric OrdinaryLowerNumerical
open PrunedConductorRounding PrunedDeletion PrunedPrimitiveMoment
open PlainSelectedUpper PlainSignedSource PlainUpperPrincipal PlainMiddleSource
open PlainNumeric60 PlainFoldTableCertificate PlainMiddleNumeric PlainMiddleWindows
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open Section4Integration.OrdinaryAPBridge
noncomputable section

def principalFactor (w : ℝ) (k : ℕ) : ℝ :=
  (1/2+9/(10*w))*(1+rowGap k)
def rowError (w : ℝ) (k : ℕ) (L : ℝ) : ℝ := (3/(133/1000:ℝ)) *
  ((50/193:ℝ)*(L*rowMass k+rowMoment k/16)/w +
    (2102*rowMass k+795)/w^2)

lemma normalize_upper_scaled {x n s v u f e w : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hs : w ≤ s) (hsq : s^2=n)
    (hv : 133/1000 ≤ v) (hu : 0 ≤ u) (hf : 0 ≤ f) (he : 0 ≤ e)
    (hx : x ≤ (n/6*v+(3/10)*s*v)*u+(50/193)*s*f+e) :
    x/(2*(n/6*v)) ≤ (1/2+9/(10*w : ℝ))*u+
      (3/(133/1000:ℝ))*((50/193)*f/w+e/w^2) := by
  have hs0 : 0 < s := by linarith
  have hv0 : 0 < v := by linarith
  have hd : 0 < 2*(n/6*v) := by positivity
  have h1 : 9/(10*s) ≤ 9/(10*w:ℝ) := by gcongr
  have h2 : (50/193:ℝ)*f/s ≤ (50/193)*f/w := by gcongr
  have h3 : e/s^2 ≤ e/w^2 := by gcongr
  have h4 : (3:ℝ)/v ≤ 3/(133/1000:ℝ) := by gcongr
  calc
    x/(2*(n/6*v)) ≤ ((n/6*v+(3/10)*s*v)*u+(50/193)*s*f+e)/(2*(n/6*v)) :=
      div_le_div_of_nonneg_right hx hd.le
    _ = (1/2+9/(10*s))*u+(3/v)*((50/193)*f/s+e/s^2) := by
      rw [← hsq]
      field_simp
      <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl h1) hu)
      (mul_le_mul h4 (add_le_add h2 h3) (by positivity) (by positivity))

theorem normalized_prime_upper {N r : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) (hr : r.Prime) (hr3 : 3 ≤ r)
    (hz : sourceZ < (r:ℝ)) (k : ℕ) (hk : k ≤ 256) (hg : 0 ≤ rowGap k)
    (L : ℝ) (hL0 : 0 ≤ L) (hL30 : L ≤ 30) (hL : Real.log (r:ℝ) ≤ L) :
    siftedA true N sourceZ r/(2*normalizingMass true N sourceZ) ≤
      principalFactor w k/(r.totient:ℝ)+rowError w k L := by
  have hN := positive_N N (by linarith)
  have hm := rowMass_nonneg k
  have ht := rowMoment_nonneg k
  have hf : 0 ≤ L*rowMass k+rowMoment k/16 := by positivity
  have he : 0 ≤ 2102*rowMass k+795 := by positivity
  have hphi : (0:ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr.pos)
  have hu : 0 ≤ (1+rowGap k)/(r.totient:ℝ) := by positivity
  by_cases hcop : N.Coprime r
  · have hx := raw_upper hlo hr hr3 hcop hz (hL.trans hL30) k
    have ha := amplitude_le hlo hhi hr hk L hL
    have hc := coefficient_le N k hk
    have hc0 := coefficient_complete_nonneg N (1/8) (by norm_num) 44 k
    have hcd := div_le_div_of_nonneg_right hc hphi.le
    have hcd0 : 0 ≤ coefficient (terms N k) 1/(r.totient:ℝ) := by positivity
    rw [abs_of_nonneg hcd0] at hx
    have hd := external_deletion_le_795 N r hlo hhi hr
    have hmain : 0 ≤ mainMass true N := by simp [mainMass]; positivity
    have hcmain := mul_le_mul_of_nonneg_right hcd hmain
    have hcsqrt := mul_le_mul_of_nonneg_left hcd
      (show 0 ≤ (3/10:ℝ)*Real.sqrt N by positivity)
    have hx' : siftedA true N sourceZ r ≤
        ((N:ℝ)/6*eulerProduct N sourceZ+(3/10)*Real.sqrt N*eulerProduct N sourceZ)*
          ((1+rowGap k)/(r.totient:ℝ))+
        (50/193)*Real.sqrt N*(L*rowMass k+rowMoment k/16)+(2102*rowMass k+795) := by
      simp only [mainMass,ite_true] at hcmain hx
      apply hx.trans
      convert add_le_add (add_le_add (add_le_add hcmain ha) hcsqrt) hd using 1 <;> ring
    have hn := normalize_upper_scaled (Nat.cast_pos.mpr hN) hw hs
      (Real.sq_sqrt (Nat.cast_nonneg N)) (volume_lower_133 N) hu hf he hx'
    convert hn using 1 <;> simp only [principalFactor,rowError,normalizingMass,ite_true,sourceZ] <;> ring
  · have hz0 := siftedA_zero_of_not_coprime true N r sourceZ (by simpa [Nat.coprime_comm] using hcop)
    rw [hz0,zero_div]
    unfold principalFactor rowError
    positivity

lemma row_window_bound {N a b : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) (ha : 44 ≤ a) (hb : b ≤ 240)
    (k : ℕ) (hk : k ≤ 256) (hg : 0 ≤ rowGap k) :
    windowSum N a b ≤ principalFactor w k*windowMass a b + rowError w k ((b:ℝ)/8)*windowCount a b := by
  calc
    _ ≤ ∑ r ∈ primeWindow a b,
        (principalFactor w k/(r.totient:ℝ)+rowError w k ((b:ℝ)/8)) := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hp,hl,hu⟩ := mem_window hr
      have haR : (44:ℝ) ≤ a := by exact_mod_cast ha
      have he := Real.add_one_le_exp ((a:ℝ)/8)
      have hr3 : 3 ≤ r := by
        have : (2:ℝ) < r := by linarith
        have : 2 < r := by exact_mod_cast this
        omega
      have hz : sourceZ < (r:ℝ) :=
        (show sourceZ ≤ Real.exp ((a:ℝ)/8) by unfold sourceZ; apply Real.exp_le_exp.mpr; linarith).trans_lt hl
      exact normalized_prime_upper hlo hhi w hw hs hp hr3 hz k hk hg _ (by positivity)
        (by
          have hbR : (b:ℝ) ≤ 240 := by exact_mod_cast hb
          linarith)
        ((Real.log_le_log (by exact_mod_cast hp.pos) hu).trans_eq (Real.log_exp _))
    _ = _ := by simp [windowMass,windowCount,Finset.sum_add_distrib,Finset.mul_sum,div_eq_mul_inv,mul_comm]

lemma row_window_bound_of_inputs {N a b : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) (ha : 44 ≤ a) (hb : b ≤ 240)
    (k : ℕ) (hk : k ≤ 256) (hg : 0 ≤ rowGap k) (m c : ℝ)
    (hm : windowMass a b ≤ m) (hc : windowCount a b ≤ c) :
    windowSum N a b ≤ principalFactor w k*m+rowError w k ((b:ℝ)/8)*c := by
  apply (row_window_bound hlo hhi w hw hs ha hb k hk hg).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left hm (by unfold principalFactor; positivity)
  · have h0 := rowMass_nonneg k
    have h1 := rowMoment_nonneg k
    exact mul_le_mul_of_nonneg_left hc (by unfold rowError; positivity)

/-- Exact separation of the common principal mass, inverse-sqrt character
cost, and inverse-N deletion cost. All row coefficients are checked separately. -/
theorem row_window_bound_coeffs {N a b : ℕ}
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ))
    (ha : 44 ≤ a) (hb : b ≤ 240) (k : ℕ) (hk : k ≤ 256)
    (hg : 0 ≤ rowGap k) (m c A B C : ℝ)
    (hm : windowMass a b ≤ m) (hc : windowCount a b ≤ c)
    (hA : (1+rowGap k)*m/2 ≤ A)
    (hB : (9/10)*(1+rowGap k)*m +
      (3/(133/1000))*(50/193)*(((b:ℝ)/8)*rowMass k+rowMoment k/16)*c ≤ B)
    (hC : (3/(133/1000))*(2102*rowMass k+795)*c ≤ C) :
    windowSum N a b ≤ A+B/w+C/w^2 := by
  calc
    _ ≤ principalFactor w k*m+rowError w k ((b:ℝ)/8)*c :=
      row_window_bound_of_inputs hlo hhi w hw hs ha hb k hk hg m c hm hc
    _ = (1+rowGap k)*m/2 +
        ((9/10)*(1+rowGap k)*m +
          (3/(133/1000))*(50/193)*(((b:ℝ)/8)*rowMass k+rowMoment k/16)*c)/w +
        ((3/(133/1000))*(2102*rowMass k+795)*c)/w^2 := by
      unfold principalFactor rowError
      ring
    _ ≤ A+B/w+C/w^2 := add_le_add
      (add_le_add hA (div_le_div_of_nonneg_right hB hw.le))
      (div_le_div_of_nonneg_right hC (sq_nonneg w))

end
end Section4.PlainMiddleScaled

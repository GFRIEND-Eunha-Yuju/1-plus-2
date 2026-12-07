import Section4.Next431MiddleSource51
import Section4.Next431Gap51

/-! Uniform numerical reduction for actual upper-sieve rows on the shared
237/4..60 window. The remaining row and bin values are finite computations. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
namespace Section4.Next431MiddleNumeric51
open scoped BigOperators Classical
open FiniteRosser RosserArithmetic RosserLogBins RosserDensityGap
open OrdinaryLowerSelection OrdinaryLowerParametric OrdinaryLowerNumerical
open PrunedConductorRounding PrunedDeletion PrunedPrimitiveMoment
open PlainSelectedUpper PlainSignedSource PlainUpperPrincipal Next431MiddleSource51
open Next431Numeric51 PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open Section4Integration.OrdinaryAPBridge
noncomputable section

def rowMass (k : ℕ) : ℝ :=
  ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower true k).1 : ℝ)/5760
def rowMoment (k : ℕ) : ℝ :=
  ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower true k).2 : ℝ)/5760
def rowGap (k : ℕ) : ℝ := (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower true k : ℝ)/(Next431Gap51.S : ℝ)

lemma rowMass_nonneg (k : ℕ) : 0 ≤ rowMass k := by unfold rowMass; positivity
lemma rowMoment_nonneg (k : ℕ) : 0 ≤ rowMoment k := by unfold rowMoment; positivity

lemma coefficient_le (N k : ℕ) (hk : k ≤ 320) :
    coefficient (terms N k) 1 ≤ eulerProduct N sourceZ*(1+rowGap k) := by
  have h := coefficient_complete_le N (1/8) (by norm_num) 51 k
  have hg := Next431Gap51.full_gap_le_integer true ⟨k,by omega⟩
  have hv := eulerProduct_pos N sourceZ
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*51 = 51/8 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hg) hv.le)

lemma amplitude_le {N r k : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (hr : r.Prime) (hk : k ≤ 320)
    (L : ℝ) (hL : Real.log (r:ℝ) ≤ L) :
    weightedAmplitude (terms N k)
      (primitiveWeight (constantWeight N (r*(table N).prod)+logWeight N*Real.log r) (logWeight N)) ≤
      3583*rowMass k+(50/193:ℝ)*Real.sqrt N*(L*rowMass k+rowMoment k/16) := by
  have hN := positive_N N (by linarith)
  have hrl : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg (by exact_mod_cast hr.one_lt.le)
  have ha : 0 ≤ constantWeight N (r*(table N).prod)+logWeight N*Real.log r :=
    add_nonneg (constantWeight_nonneg hN _) (mul_nonneg (logWeight_nonneg N) hrl)
  have h := Next431Amplitude51.selected_amplitude_le N true k hk _ _ ha (logWeight_nonneg N)
  have h' : weightedAmplitude (terms N k)
      (primitiveWeight (constantWeight N (r*(table N).prod)+logWeight N*Real.log r) (logWeight N)) ≤
      (constantWeight N (r*(table N).prod)+logWeight N*Real.log r)*rowMass k+
        logWeight N*rowMoment k/16 := by
    convert h using 1 <;> simp only [rowMass,rowMoment] <;> ring
  have hc : constantWeight N (r*(table N).prod) ≤ 3583 := by
    have hi := input_loss_le_3581 N r hlo hhi hr
    unfold constantWeight
    linarith
  have hm := rowMass_nonneg k
  have hc' := mul_le_mul_of_nonneg_right hc hm
  have hl' := mul_le_mul_of_nonneg_right hL (mul_nonneg (logWeight_nonneg N) hm)
  unfold logWeight at *
  nlinarith

end
end Section4.Next431MiddleNumeric51

import Section4.Next318MiddleNumeric
import Section4.Next321Numeric
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next321MiddleNumeric
open scoped BigOperators Classical
open FiniteRosser RosserArithmetic RosserLogBins RosserDensityGap
open OrdinaryLowerSelection OrdinaryLowerParametric OrdinaryLowerNumerical
open PrunedConductorRounding PrunedDeletion PrunedPrimitiveMoment
open PlainSelectedUpper PlainSignedSource PlainUpperPrincipal Next318MiddleSource
open Next318Numeric PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open Section4Integration.OrdinaryAPBridge
noncomputable section

open Next318MiddleNumeric
lemma amplitude_le {N r k : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (hr : r.Prime) (hk : k ≤ 256)
    (L : ℝ) (hL : Real.log (r:ℝ) ≤ L) :
    weightedAmplitude (terms N k)
      (primitiveWeight (constantWeight N (r*(table N).prod)+logWeight N*Real.log r) (logWeight N)) ≤
      2475*rowMass k+(50/193:ℝ)*Real.sqrt N*(L*rowMass k+rowMoment k/16) := by
  have hN := positive_N N (by linarith)
  have hrl : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg (by exact_mod_cast hr.one_lt.le)
  have ha : 0 ≤ constantWeight N (r*(table N).prod)+logWeight N*Real.log r :=
    add_nonneg (constantWeight_nonneg hN _) (mul_nonneg (logWeight_nonneg N) hrl)
  have h := Next318Amplitude.selected_amplitude_le N true k hk _ _ ha (logWeight_nonneg N)
  have h' : weightedAmplitude (terms N k)
      (primitiveWeight (constantWeight N (r*(table N).prod)+logWeight N*Real.log r) (logWeight N)) ≤
      (constantWeight N (r*(table N).prod)+logWeight N*Real.log r)*rowMass k+
        logWeight N*rowMoment k/16 := by
    convert h using 1 <;> simp only [rowMass,rowMoment] <;> ring
  have hc : constantWeight N (r*(table N).prod) ≤ 2475 := by
    have hi := Next321Numeric.input_loss_le_2473 N r hlo hhi hr
    unfold constantWeight
    linarith
  have hm := rowMass_nonneg k
  have hc' := mul_le_mul_of_nonneg_right hc hm
  have hl' := mul_le_mul_of_nonneg_right hL (mul_nonneg (logWeight_nonneg N) hm)
  unfold logWeight at *
  nlinarith

end
end Section4.Next321MiddleNumeric

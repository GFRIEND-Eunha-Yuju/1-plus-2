import Main
import ChenSections.GRHHypotheses

/-!
# The checked upstream GRH, without the ChenSections aggregate

Only the upstream `Main` and the small hypothesis-class module are imported.
The proof uses the original checked declarations, not a GRH parameter. This
module deliberately installs no global instance; callers can install the
provided theorem as a local instance. Quantitative zero estimates and their
ranges are not strengthened by this bridge.
-/

namespace Section4Integration.CheckedGRH

/-- The actual upstream RH and primitive Dirichlet GRH supply the analytic class. -/
theorem manuscript_grh : ChenSections.GeneralizedRiemannHypothesis where
  riemann := riemannHypothesis
  primitive_zero_on_line := LFunction_eq_zero_re_of_isPrimitive

end Section4Integration.CheckedGRH

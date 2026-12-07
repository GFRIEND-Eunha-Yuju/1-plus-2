import Section4Integration.LinearProductionPrefix032
import Lean.Util.CollectAxioms

namespace LinearProductionPrefix032Audit
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProductionGap Section4Integration.LinearPsiSieveBins
noncomputable section
/-- Actual prefix thirty-two; not the complete top416 table and not a cell budget. -/
theorem production_prefix32 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 32) ≤
      (table capacity upper_32 lower_32 b k : ℝ)/scale := gap_32 b k
end
end LinearProductionPrefix032Audit

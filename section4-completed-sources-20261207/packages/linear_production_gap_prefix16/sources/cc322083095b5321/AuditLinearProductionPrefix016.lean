import Section4Integration.LinearProductionPrefix016
import Lean.Util.CollectAxioms

namespace LinearProductionPrefix016Audit
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProductionGap Section4Integration.LinearPsiSieveBins
noncomputable section
/-- Actual prefix sixteen; not the complete top416 table and not a cell budget. -/
theorem production_prefix16 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 16) ≤
      (table capacity upper_16 lower_16 b k : ℝ)/scale := gap_16 b k
end
end LinearProductionPrefix016Audit

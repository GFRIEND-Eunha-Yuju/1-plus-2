import Section4Integration.LinearProductionPrefix064
import Lean.Util.CollectAxioms

namespace LinearProductionPrefix064Audit
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProductionGap Section4Integration.LinearPsiSieveBins
noncomputable section
/-- Actual prefix sixty-four; not the complete top416 table and not a cell budget. -/
theorem production_prefix64 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 64) ≤
      (table capacity upper_64 lower_64 b k : ℝ)/scale := gap_64 b k
end
end LinearProductionPrefix064Audit

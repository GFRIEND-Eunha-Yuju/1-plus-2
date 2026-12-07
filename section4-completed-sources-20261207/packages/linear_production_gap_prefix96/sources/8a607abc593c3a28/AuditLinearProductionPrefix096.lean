import Section4Integration.LinearProductionPrefix096
import Lean.Util.CollectAxioms

namespace LinearProductionPrefix096Audit
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProductionGap Section4Integration.LinearPsiSieveBins
noncomputable section
/-- Actual prefix ninety-six; not the complete top416 table and not a cell budget. -/
theorem production_prefix96 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 96) ≤
      (table capacity upper_96 lower_96 b k : ℝ)/scale := gap_96 b k
end
end LinearProductionPrefix096Audit

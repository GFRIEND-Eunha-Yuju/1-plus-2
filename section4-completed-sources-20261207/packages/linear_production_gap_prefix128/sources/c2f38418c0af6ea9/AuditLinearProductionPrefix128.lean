import Section4Integration.LinearProductionPrefix128
import Lean.Util.CollectAxioms
namespace LinearProductionPrefix128Audit
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProductionGap
open Section4Integration.LinearPsiSieveBins
noncomputable section
theorem production_prefix128 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 128) ≤
      (table capacity upper_128 lower_128 b k : ℝ)/scale := gap_128 b k
end
end LinearProductionPrefix128Audit

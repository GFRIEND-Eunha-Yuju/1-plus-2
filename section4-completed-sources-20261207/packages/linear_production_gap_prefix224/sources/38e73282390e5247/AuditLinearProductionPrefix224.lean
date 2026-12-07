import Section4Integration.LinearProductionPrefix224
import Lean.Util.CollectAxioms
namespace LinearProductionPrefix224Audit
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProductionGap
open Section4Integration.LinearPsiSieveBins
noncomputable section
theorem production_prefix224 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 224) ≤
      (table capacity upper_224 lower_224 b k : ℝ)/scale := gap_224 b k
end
end LinearProductionPrefix224Audit

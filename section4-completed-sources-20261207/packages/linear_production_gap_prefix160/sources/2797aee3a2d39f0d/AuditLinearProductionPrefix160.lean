import Section4Integration.LinearProductionPrefix160
import Lean.Util.CollectAxioms
namespace LinearProductionPrefix160Audit
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProductionGap
open Section4Integration.LinearPsiSieveBins
noncomputable section
theorem production_prefix160 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 160) ≤
      (table capacity upper_160 lower_160 b k : ℝ)/scale := gap_160 b k
end
end LinearProductionPrefix160Audit

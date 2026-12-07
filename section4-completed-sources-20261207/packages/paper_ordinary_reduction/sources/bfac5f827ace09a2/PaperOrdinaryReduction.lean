import Section4Integration.QuadraticPaperSource
import Section4Integration.OrdinaryLinearSharp

/-!
Actual-source ordinary lower reductions at the exact logged selectors for all
original paper cells. Both analytic branches keep signed weights, primitive
multiplicities and all correction charges. This is NOT a proof of the printed
per-cell numerical budgets and does not construct SourceAnalyticBounds.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Section4Integration.PaperOrdinaryReduction
open scoped BigOperators Classical
open Section4 Section4.Strategy
open Section4.FiniteRosser Section4.RosserArithmetic Section4.RosserLocalDensity
open Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerMain Section4.OrdinaryLowerGrouped
open Section4.OrdinaryLowerGapComparison Section4.OrdinaryLowerNumerical
open Section4.OrdinaryLowerAmplitude Section4.OrdinaryLowerParametric
open Section4.PrunedConductorRounding Section4.PrunedDeletion
open Section4.PrunedPrimitiveMoment Section4.RemovedPrimePowers
open Section4Integration.OrdinarySourceParameters
open Section4Integration.QuadraticPaperSource
noncomputable section

/-- The linear source expression uses the proven 5/6 estimate, not the still
unproved paper coefficient 0.5375. No square or deletion charge is discarded. -/
def paperLinearFiniteLower (c : Cell) (N : Nat) : ℝ :=
  let h := (paperStrategy c).step
  let top := (paperStrategy c).zIndex
  let k := selectedK c
  1 - normalizedGap (logCost h) fullDensity false k (completeOddPrimes h top) -
    (weightedAmplitude (lowerTerms (logCost h) k (completePrimes N h top))
      (Section4Integration.OrdinaryLinearSharp.linearWeight N (completePrimes N h top)) +
      middleDebit false N (paperZ c) (paperY c) +
      squareDebit false N (paperZ c) + Section4Integration.OrdinaryCorrections.deletionLoss false N) /
        normalizingMass false N (paperZ c)

theorem linear_paper_ordinary_lower
    (c : Cell) (hc : c ∈ paperCells) (hq : quadraticCell c = false)
    (N : Nat) (he : Even N) (hN : InCell c N) :
    paperLinearFiniteLower c N ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  obtain ⟨hh, hk, hlo, _hlevel⟩ := paper_parameter_domain c hc N hN
  have hn : 0 < N := by
    by_contra hn
    have hz : N = 0 := Nat.eq_zero_of_not_pos hn
    subst N
    norm_num at hlo
  have hlo' : 42.83 ≤ Real.log (N : ℝ) := by linarith
  have hz : Real.exp ((paperStrategy c).step * (paperStrategy c).zIndex) =
      paperZ c := by
    simp only [paperZ, SourceStrategy.z, mul_comm]
  have hb := Section4Integration.OrdinaryLinearSharp.linear_ordinary_lower hn he hlo'
    (paperStrategy c).step hh (paperStrategy c).zIndex (selectedK c) hk (paperY c)
  simpa only [paperLinearFiniteLower, hq, hz] using hb

/-- A single explicit reduction expression. Branch selection is the original
paper's quadraticCell, not an extra caller choice. -/
def paperFiniteOrdinaryLower (c : Cell) (N : Nat) : ℝ :=
  if quadraticCell c = true then paperQuadraticFiniteLower c N
  else paperLinearFiniteLower c N

/-- Uniform analytic reduction for all 2019 source cells. The left hand side
remains to be certified against each cell's printed ordinary budget. -/
theorem paper_ordinary_source_reduction
    (c : Cell) (hc : c ∈ paperCells) (N : Nat) (he : Even N) (hN : InCell c N) :
    paperFiniteOrdinaryLower c N ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  cases hq : quadraticCell c with
  | false =>
    simpa only [paperFiniteOrdinaryLower, hq, Bool.false_eq_true, ↓reduceIte] using
      linear_paper_ordinary_lower c hc hq N he hN
  | true =>
    simpa only [paperFiniteOrdinaryLower, hq, ↓reduceIte] using
      quadratic_paper_ordinary_lower c hc hq N he hN

end
end Section4Integration.PaperOrdinaryReduction

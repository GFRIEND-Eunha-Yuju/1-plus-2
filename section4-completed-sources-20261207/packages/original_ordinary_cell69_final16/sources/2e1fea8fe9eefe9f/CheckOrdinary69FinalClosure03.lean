import Ordinary69.Cell69SourceClosure02
import Lean.Util.CollectAxioms

/-!
SOURCE_ONLY: independently authored literal contracts and fail-closed raw audit.
This file has NOT been compiled, executed, or kernel-replayed. It is not a receipt.
Only the three final-closure bridges are new stored mathematical modules.
The selected parent APIs are inspected, not rebuilt. All other imported
modules are dependencies, not newly owned modules. No filesystem tree is scanned.

Every raw type, proof/definition body (including opaque values), and inductive
constructor edge is traversed. Canonical GRH is checked independently and then
PER ROOT. A pure declaration cannot borrow another root's analytic permission.
Unknown/generated/private declarations default to ZERO_GRH, never to CANONICAL8.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
open Lean Elab Command
open Section4 Section4.Strategy Section4.OrdinaryLowerParametric
open Section4Integration.OrdinaryCorrections Section4Integration.OrdinaryProgressions
open scoped ArithmeticFunction.vonMangoldt BigOperators Classical

noncomputable section
namespace Ordinary69.FinalClosure03ContractCheck

-- Literal definitions: neither inferred from target types nor obtained by reduction
-- of an unreviewed target body. References to other pinned definitions are explicit.
private def expected_original69 : Cell :=
  ⟨14912, 14976, 202884263, 172809452, 11087088, 1⟩

private def expected_endpointScale : Nat := 256

private def expected_valueScale : Nat := 1000000000

private def expected_contains (c : Cell) (x : ℝ) : Prop :=
  (c.lo : ℝ) ≤ x ∧ x ≤ (c.hi : ℝ)

private def expected_inCell (c : Cell) (N : ℕ) : Prop :=
  c.Contains ((endpointScale : ℝ) * Real.log (N : ℝ))

private def expected_quadraticCell (c : Cell) : Bool :=
  decide (c.hi ≤ 106 * endpointScale)

private def expected_strategy_step (s : SourceStrategy) : ℝ :=
  (s.stepNum : ℝ) / s.stepDen

private def expected_strategy_z (s : SourceStrategy) : ℝ :=
  Real.exp (s.zIndex * s.step)

private def expected_strategy_y (s : SourceStrategy) : ℝ :=
  Real.exp (s.yIndex * s.step)

private def expected_paperStrategy (c : Cell) : SourceStrategy :=
  Section4.Strategy.lookup c paperStrategies

private def expected_paperZ (c : Cell) : ℝ := (paperStrategy c).z

private def expected_paperY (c : Cell) : ℝ := (paperStrategy c).y

private def expected_normalizingMass (quadratic : Bool) (N : ℕ) (z : ℝ) : ℝ :=
  if quadratic then ((N : ℝ) / (@OfNat.ofNat ℝ (nat_lit 6) (@instOfNatAtLeastTwo ℝ (nat_lit 6) Real.instNatCast Section4.normalizingMass._proof_1))) * eulerProduct N z
  else ((N : ℝ) / (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Section4.normalizingMass._proof_2))) * eulerProduct N z

private def expected_ordinaryPrimeSum (quadratic : Bool) (N : ℕ) (z y : ℝ) : ℝ :=
  ∑ p ∈ primeCandidates N,
    arithSieveCoefficient z y (N - p) * primeWeight quadratic N p

private def expected_primeCandidates (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p.Prime ∧ p.Coprime N)

private def expected_primeWeight (quadratic : Bool) (N p : ℕ) : ℝ :=
  if quadratic then
    Real.log (p : ℝ) * ((p : ℝ) / N) * (1 - (p : ℝ) / N)
  else Real.log (p : ℝ) * (1 - (p : ℝ) / N)

private def expected_arithSieveCoefficient (z y : ℝ) (m : ℕ) : ℝ :=
  if 2 ≤ m ∧ SiftedComplement z m then
    sieveCoefficient (mediumPrimeFactors z y m).card (repeatedPrimeFactors z m).card
  else 0

private def expected_rawArithSieveCoefficient (z y : ℝ) (m : ℕ) : ℝ :=
  sieveCoefficient (mediumPrimeFactors z y m).card (repeatedPrimeFactors z m).card

private def expected_rawComplements (N : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range N).filter fun m => 1 ≤ m ∧ (N-m).Coprime N ∧
    ∀ p ∈ m.primeFactors, p ≠ 2 → z < (p : ℝ)

private def expected_rawScore (quadratic : Bool) (N : ℕ) (z y : ℝ) : ℝ :=
  ∑ m ∈ rawComplements N z,
    (Λ (N-m) * shape quadratic N (N-m)) * rawArithSieveCoefficient z y m

private def expected_shape (quadratic : Bool) (N t : ℕ) : ℝ :=
  if quadratic then ((t : ℝ) / N) * (1 - (t : ℝ) / N)
  else 1 - (t : ℝ) / N

private def expected_shapeCap (quadratic : Bool) : ℝ :=
  if quadratic then 1 / (@OfNat.ofNat ℝ (nat_lit 4) (@instOfNatAtLeastTwo ℝ (nat_lit 4) Real.instNatCast Section4Integration.OrdinaryCorrections.shapeCap._proof_1)) else 1

private def expected_deletionLoss (quadratic : Bool) (N : ℕ) : ℝ :=
  shapeCap quadratic * ((N.sqrt : ℝ) + 1) * Real.log N

private def expected_sourceWeight (quadratic : Bool) (N t : ℕ) : ℝ :=
  Λ t * shape quadratic N t

private def expected_siftedA (quadratic : Bool) (N : ℕ) (z : ℝ) (r : ℕ) : ℝ :=
  ChenSections.LowerCounting.divisibilityWeight (rawComplements N z)
    (fun m => sourceWeight quadratic N (N-m)) r

private def expected_middleDebit (b : Bool) (N : ℕ) (z y : ℝ) : ℝ :=
  (∑ q ∈ ChenSections.LowerCounting.sievePrimes N z (fun q => (q : ℝ) ≤ y),
    siftedA b N z q) / (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Section4.OrdinaryLowerParametric.middleDebit._proof_1))

private def expected_squareDebit (b : Bool) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ q ∈ ChenSections.LowerCounting.sievePrimes N z (fun _ => True),
    siftedA b N z (q*q)

private def expected_headWeight : ℝ :=
  (@OfNat.ofNat ℝ (nat_lit 18852636518430877490867278835981511) (@instOfNatAtLeastTwo ℝ (nat_lit 18852636518430877490867278835981511) Real.instNatCast Ordinary69.SquareAssembly.headWeight._proof_1)) /
    (@OfNat.ofNat ℝ (nat_lit 25000000000000000000000000000000000000) (@instOfNatAtLeastTwo ℝ (nat_lit 25000000000000000000000000000000000000) Real.instNatCast Ordinary69.SquareAssembly.headWeight._proof_2))

private def expected_squareDeletionBound : ℝ :=
  Ordinary69.SquareAssembly.headWeight + 1/(@OfNat.ofNat ℝ (nat_lit 10000000000000000) (@instOfNatAtLeastTwo ℝ (nat_lit 10000000000000000) Real.instNatCast Ordinary69.SquareAssembly.squareDeletionBound._proof_1)) + (@OfNat.ofNat ℝ (nat_lit 3) (@instOfNatAtLeastTwo ℝ (nat_lit 3) Real.instNatCast Ordinary69.SquareAssembly.squareDeletionBound._proof_2))/(@OfNat.ofNat ℝ (nat_lit 12500) (@instOfNatAtLeastTwo ℝ (nat_lit 12500) Real.instNatCast Ordinary69.SquareAssembly.squareDeletionBound._proof_3))

private theorem expected_raw_source_identity (quadratic : Bool) {N : ℕ}
    (he : Even N) (z y : ℝ) :
    rawScore quadratic N z y = siftedA quadratic N z 1 -
      (∑ q ∈ ChenSections.LowerCounting.sievePrimes N z (fun q => (q : ℝ) ≤ y),
        siftedA quadratic N z q) / 2 -
      ∑ q ∈ ChenSections.LowerCounting.sievePrimes N z (fun _ => True),
        siftedA quadratic N z (q*q) := by
  exact rawScore_eq_siftedA quadratic he z y

private theorem expected_raw_source_lower (quadratic : Bool) {N : ℕ}
    (hN : 0 < N) (he : Even N) (z y : ℝ) :
    rawScore quadratic N z y - deletionLoss quadratic N ≤
      ordinaryPrimeSum quadratic N z y := by
  exact ordinaryPrimeSum_ge_raw_sub_deletion quadratic hN he z y

private theorem expected_mass_pos (quadratic : Bool) {N : ℕ} (hN : 0 < N) (z : ℝ) :
    0 < normalizingMass quadratic N z := by
  exact normalizingMass_pos quadratic hN z

private theorem expected_positive_N {N : ℕ} (h : 43 ≤ Real.log (N : ℝ)) : 0 < N := by
  exact nat_pos_of_log_ge_43 h

-- Independent algebra proof: does not invoke the new RawNormalization theorem.
private theorem expected_normalized_raw_identity (quadratic : Bool) {N : ℕ}
    (he : Even N) (z y : ℝ) :
    (rawScore quadratic N z y - deletionLoss quadratic N) /
        normalizingMass quadratic N z =
      siftedA quadratic N z 1 / normalizingMass quadratic N z -
      middleDebit quadratic N z y / normalizingMass quadratic N z -
      (squareDebit quadratic N z + deletionLoss quadratic N) /
        normalizingMass quadratic N z := by
  rw [expected_raw_source_identity quadratic he z y]
  unfold middleDebit squareDebit
  ring


private theorem literal_six_fields :
    Ordinary69.Cell69SourceClosure02.cell69.lo = 14912 ∧
    Ordinary69.Cell69SourceClosure02.cell69.hi = 14976 ∧
    Ordinary69.Cell69SourceClosure02.cell69.ordinary = 202884263 ∧
    Ordinary69.Cell69SourceClosure02.cell69.principal = 172809452 ∧
    Ordinary69.Cell69SourceClosure02.cell69.character = 11087088 ∧
    Ordinary69.Cell69SourceClosure02.cell69.endpoint = 1 := by decide

private def expected_primeWindow (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime

private def expected_sourceWindow (s : ℕ → ℝ) (a b : ℝ) : ℝ :=
  ∑ p ∈ Ordinary69.PrimePsi.primeWindow a b, s p

private def expected_summand (N p : ℕ) : ℝ :=
  siftedA true N (Real.exp ((@OfNat.ofNat ℝ (nat_lit 11) (@instOfNatAtLeastTwo ℝ (nat_lit 11) Real.instNatCast Ordinary69.HybridSource.summand._proof_1))/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Ordinary69.HybridSource.summand._proof_2)))) p / ((@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Ordinary69.HybridSource.summand._proof_2)) * normalizingMass true N (Real.exp ((@OfNat.ofNat ℝ (nat_lit 11) (@instOfNatAtLeastTwo ℝ (nat_lit 11) Real.instNatCast Ordinary69.HybridSource.summand._proof_1))/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Ordinary69.HybridSource.summand._proof_2)))))

private def expected_middleBound : ℝ := (@OfNat.ofNat ℝ (nat_lit 1206876146853145784069169354572865237500443364228207286391692462546862386438067) (@instOfNatAtLeastTwo ℝ (nat_lit 1206876146853145784069169354572865237500443364228207286391692462546862386438067) Real.instNatCast Ordinary69.Prefix64MiddleClosure02.middleBound._proof_1))/(@OfNat.ofNat ℝ (nat_lit 1910106766935150000000000000000000000000000000000000000000000000000000000000000) (@instOfNatAtLeastTwo ℝ (nat_lit 1910106766935150000000000000000000000000000000000000000000000000000000000000000) Real.instNatCast Ordinary69.Prefix64MiddleClosure02.middleBound._proof_2)) + (@OfNat.ofNat ℝ (nat_lit 163691) (@instOfNatAtLeastTwo ℝ (nat_lit 163691) Real.instNatCast Ordinary69.Prefix64MiddleClosure02.middleBound._proof_3))/(@OfNat.ofNat ℝ (nat_lit 1000000) (@instOfNatAtLeastTwo ℝ (nat_lit 1000000) Real.instNatCast Ordinary69.Prefix64MiddleClosure02.middleBound._proof_4))

private theorem expected_split (s : ℕ → ℝ) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    Ordinary69.PrimePsi.sourceWindow s a c = Ordinary69.PrimePsi.sourceWindow s a b +
      Ordinary69.PrimePsi.sourceWindow s b c := by
  exact Ordinary69.PrimePsi.source_window_split s hab hbc

private theorem expected_window_range {p : ℕ}
    (hp : p ∈ Ordinary69.PrimePsi.primeWindow (11/2) 17) :
    245 ≤ p ∧ p < 24154953 := by
  exact Ordinary69.Prefix64Window.window_integer_range hp

private theorem expected_window_subset :
    Ordinary69.PrimePsi.primeWindow (11/2) 17 ⊆
      Ordinary69.PrimePsi.primeWindow (11/2) (81/4) := by
  exact Ordinary69.Prefix64Window.window_source_subset

private theorem expected_middle_source {N : ℕ}
    (hlo : 233/4 ≤ Real.log (N:ℝ)) :
    middleDebit true N (Real.exp (11/2)) (Real.exp (81/4)) /
      normalizingMass true N (Real.exp (11/2)) ≤
        Ordinary69.PrimePsi.sourceWindow (Ordinary69.HybridSource.summand N) (11/2) (81/4) := by
  exact Ordinary69.HybridSource.actual_middle_le_window hlo

private theorem expected_level3 {N : ℕ}
    (P : Finset ℕ) (hp : Ordinary69.Prefix64Source.InSourceWindow P)
    (hlo : 233/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60)
    (hrange : ∀ p ∈ P, 245 ≤ p ∧ p < 24154953) :
    (∑ p ∈ P, Ordinary69.HybridSource.summand N p) ≤ (1206876146853145784069169354572865237500443364228207286391692462546862386438067/1910106766935150000000000000000000000000000000000000000000000000000000000000000:ℝ) := by
  exact Ordinary69.Prefix64Level3_000.finite_source_sum P hp hlo hhi hrange

private theorem expected_tail {N : ℕ} (hlo : 233/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    Ordinary69.PrimePsi.sourceWindow
      (fun p => siftedA true N (Real.exp (11/2)) p /
        (2 * normalizingMass true N (Real.exp (11/2)))) 17 (81/4) ≤
      (163691/1000000:ℝ) := by
  exact Ordinary69.Tail65.actual_half_normalized_tail_le hlo hhi

private theorem expected_sifted (N : ℕ)
    (hlo : 233/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    (999462/1000000:ℝ) ≤ siftedA true N (Real.exp (11/2)) 1 /
      normalizingMass true N (Real.exp (11/2)) := by
  exact Ordinary69.RescaledSifted.normalized_sifted_lower_999462 N hlo hhi

private theorem expected_square {N : ℕ} (he : Even N)
    (hlo : 233/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 117/2) :
    (squareDebit true N (Real.exp (11/2)) + deletionLoss true N) /
      normalizingMass true N (Real.exp (11/2)) < Ordinary69.SquareAssembly.squareDeletionBound := by
  exact Ordinary69.SquareAssembly.normalized_square_add_deletion_lt he hlo hhi

private theorem expected_prefix {N : ℕ} (hlo : 233/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    (∑ p ∈ Ordinary69.PrimePsi.primeWindow (11/2) 17,
      Ordinary69.HybridSource.summand N p) ≤ (1206876146853145784069169354572865237500443364228207286391692462546862386438067/1910106766935150000000000000000000000000000000000000000000000000000000000000000:ℝ) := by
  exact Ordinary69.Prefix64ActualWindow.actual_prefix_upper hlo hhi

private theorem expected_full_window {N : ℕ} (hlo : 233/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    Ordinary69.PrimePsi.sourceWindow (Ordinary69.HybridSource.summand N) (11/2) (81/4) ≤
      Ordinary69.Prefix64MiddleClosure02.middleBound := by
  exact Ordinary69.Prefix64MiddleClosure02.actual_full_window_upper hlo hhi

private theorem expected_actual_middle {N : ℕ} (hlo : 233/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    middleDebit true N (Real.exp (11/2)) (Real.exp (81/4)) /
      normalizingMass true N (Real.exp (11/2)) ≤ Ordinary69.Prefix64MiddleClosure02.middleBound := by
  exact Ordinary69.Prefix64MiddleClosure02.actual_middle_upper hlo hhi

private theorem expected_fixed_budget_margin :
    (202884263/1000000000:ℝ) < 999462/1000000 -
      Ordinary69.Prefix64MiddleClosure02.middleBound - Ordinary69.SquareAssembly.squareDeletionBound := by
  norm_num [Ordinary69.Prefix64MiddleClosure02.middleBound,
    Ordinary69.SquareAssembly.squareDeletionBound, Ordinary69.SquareAssembly.headWeight]

private theorem expected_actual_ordinary {N : ℕ} (he : Even N)
    (hlo : 233/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 117/2) :
    (202884263/1000000000:ℝ) <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (81/4)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have hN : 0 < N := expected_positive_N (by linarith only [hlo])
  have h60 : Real.log (N:ℝ) ≤ 60 := by linarith only [hhi]
  have hS := expected_sifted N hlo h60
  have hM := expected_actual_middle (N := N) hlo h60
  have hQ := expected_square he hlo hhi
  have hraw := div_le_div_of_nonneg_right
    (expected_raw_source_lower true hN he (Real.exp (11/2)) (Real.exp (81/4)))
    (expected_mass_pos true hN (Real.exp (11/2))).le
  rw [expected_normalized_raw_identity true he (Real.exp (11/2)) (Real.exp (81/4))] at hraw
  linarith only [hS, hM, hQ, hraw, expected_fixed_budget_margin]

private theorem expected_cell_strategy :
    quadraticCell Ordinary69.Cell69SourceClosure02.cell69 = true ∧
    (paperStrategy Ordinary69.Cell69SourceClosure02.cell69).stepNum = 1 ∧
    (paperStrategy Ordinary69.Cell69SourceClosure02.cell69).stepDen = 8 ∧
    (paperStrategy Ordinary69.Cell69SourceClosure02.cell69).zIndex = 44 ∧
    (paperStrategy Ordinary69.Cell69SourceClosure02.cell69).yIndex = 162 := by
  exact Ordinary69.Cell69SourceClosure02.cell69_strategy

private theorem expected_cell_cutoffs :
    paperZ Ordinary69.Cell69SourceClosure02.cell69 = Real.exp (11/2) ∧ paperY Ordinary69.Cell69SourceClosure02.cell69 = Real.exp (81/4) := by
  exact Ordinary69.Cell69SourceClosure02.cell69_cutoffs

private theorem expected_cell_index :
    paperCells[69]? = some Ordinary69.Cell69SourceClosure02.cell69 := by
  exact Ordinary69.Cell69SourceClosure02.cell69_at_original_index

private theorem expected_cell_mem :
    Ordinary69.Cell69SourceClosure02.cell69 ∈ paperCells := by exact Ordinary69.Cell69SourceClosure02.cell69_mem_paperCells

private theorem expected_cell_source (N : ℕ) (he : Even N)
    (hcell : InCell Ordinary69.Cell69SourceClosure02.cell69 N) :
    (Ordinary69.Cell69SourceClosure02.cell69.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell Ordinary69.Cell69SourceClosure02.cell69) N (paperZ Ordinary69.Cell69SourceClosure02.cell69) (paperY Ordinary69.Cell69SourceClosure02.cell69) /
        normalizingMass (quadraticCell Ordinary69.Cell69SourceClosure02.cell69) N (paperZ Ordinary69.Cell69SourceClosure02.cell69) := by
  exact Ordinary69.Cell69SourceClosure02.cell69_source_ordinary_lower N he hcell

private theorem expected_index_source (c : Cell)
    (hc : paperCells[69]? = some c) (N : ℕ) (he : Even N) (hcell : InCell c N) :
    (c.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  exact Ordinary69.Cell69SourceClosure02.original_index_source_ordinary_lower c hc N he hcell

end Ordinary69.FinalClosure03ContractCheck
end

private def ordinary69FinalClosure03ExactContracts : List (Name × Name × Bool) := [
  (`Ordinary69.Cell69SourceClosure02.cell69, ``Ordinary69.FinalClosure03ContractCheck.expected_original69, true),
  (`Section4.endpointScale, ``Ordinary69.FinalClosure03ContractCheck.expected_endpointScale, true),
  (`Section4.valueScale, ``Ordinary69.FinalClosure03ContractCheck.expected_valueScale, true),
  (`Section4.Cell.Contains, ``Ordinary69.FinalClosure03ContractCheck.expected_contains, true),
  (`Section4.InCell, ``Ordinary69.FinalClosure03ContractCheck.expected_inCell, true),
  (`Section4.quadraticCell, ``Ordinary69.FinalClosure03ContractCheck.expected_quadraticCell, true),
  (`Section4.Strategy.SourceStrategy.step, ``Ordinary69.FinalClosure03ContractCheck.expected_strategy_step, true),
  (`Section4.Strategy.SourceStrategy.z, ``Ordinary69.FinalClosure03ContractCheck.expected_strategy_z, true),
  (`Section4.Strategy.SourceStrategy.y, ``Ordinary69.FinalClosure03ContractCheck.expected_strategy_y, true),
  (`Section4.Strategy.paperStrategy, ``Ordinary69.FinalClosure03ContractCheck.expected_paperStrategy, true),
  (`Section4.Strategy.paperZ, ``Ordinary69.FinalClosure03ContractCheck.expected_paperZ, true),
  (`Section4.Strategy.paperY, ``Ordinary69.FinalClosure03ContractCheck.expected_paperY, true),
  (`Section4.normalizingMass, ``Ordinary69.FinalClosure03ContractCheck.expected_normalizingMass, true),
  (`Section4.ordinaryPrimeSum, ``Ordinary69.FinalClosure03ContractCheck.expected_ordinaryPrimeSum, true),
  (`Section4.primeCandidates, ``Ordinary69.FinalClosure03ContractCheck.expected_primeCandidates, true),
  (`Section4.primeWeight, ``Ordinary69.FinalClosure03ContractCheck.expected_primeWeight, true),
  (`Section4.arithSieveCoefficient, ``Ordinary69.FinalClosure03ContractCheck.expected_arithSieveCoefficient, true),
  (`Section4.rawArithSieveCoefficient, ``Ordinary69.FinalClosure03ContractCheck.expected_rawArithSieveCoefficient, true),
  (`Section4Integration.OrdinaryCorrections.rawComplements, ``Ordinary69.FinalClosure03ContractCheck.expected_rawComplements, true),
  (`Section4Integration.OrdinaryCorrections.rawScore, ``Ordinary69.FinalClosure03ContractCheck.expected_rawScore, true),
  (`Section4Integration.OrdinaryCorrections.shape, ``Ordinary69.FinalClosure03ContractCheck.expected_shape, true),
  (`Section4Integration.OrdinaryCorrections.shapeCap, ``Ordinary69.FinalClosure03ContractCheck.expected_shapeCap, true),
  (`Section4Integration.OrdinaryCorrections.deletionLoss, ``Ordinary69.FinalClosure03ContractCheck.expected_deletionLoss, true),
  (`Section4Integration.OrdinaryProgressions.sourceWeight, ``Ordinary69.FinalClosure03ContractCheck.expected_sourceWeight, true),
  (`Section4Integration.OrdinaryProgressions.siftedA, ``Ordinary69.FinalClosure03ContractCheck.expected_siftedA, true),
  (`Section4.OrdinaryLowerParametric.middleDebit, ``Ordinary69.FinalClosure03ContractCheck.expected_middleDebit, true),
  (`Section4.OrdinaryLowerParametric.squareDebit, ``Ordinary69.FinalClosure03ContractCheck.expected_squareDebit, true),
  (`Ordinary69.SquareAssembly.headWeight, ``Ordinary69.FinalClosure03ContractCheck.expected_headWeight, true),
  (`Ordinary69.SquareAssembly.squareDeletionBound, ``Ordinary69.FinalClosure03ContractCheck.expected_squareDeletionBound, true),
  (`Section4Integration.OrdinaryProgressions.rawScore_eq_siftedA, ``Ordinary69.FinalClosure03ContractCheck.expected_raw_source_identity, false),
  (`Section4Integration.OrdinaryCorrections.ordinaryPrimeSum_ge_raw_sub_deletion, ``Ordinary69.FinalClosure03ContractCheck.expected_raw_source_lower, false),
  (`Section4.normalizingMass_pos, ``Ordinary69.FinalClosure03ContractCheck.expected_mass_pos, false),
  (`Section4.nat_pos_of_log_ge_43, ``Ordinary69.FinalClosure03ContractCheck.expected_positive_N, false),
  (`Ordinary69.PrimePsi.primeWindow, ``Ordinary69.FinalClosure03ContractCheck.expected_primeWindow, true),
  (`Ordinary69.PrimePsi.sourceWindow, ``Ordinary69.FinalClosure03ContractCheck.expected_sourceWindow, true),
  (`Ordinary69.HybridSource.summand, ``Ordinary69.FinalClosure03ContractCheck.expected_summand, true),
  (`Ordinary69.Prefix64MiddleClosure02.middleBound, ``Ordinary69.FinalClosure03ContractCheck.expected_middleBound, true),
  (`Ordinary69.PrimePsi.source_window_split, ``Ordinary69.FinalClosure03ContractCheck.expected_split, false),
  (`Ordinary69.Prefix64Window.window_integer_range, ``Ordinary69.FinalClosure03ContractCheck.expected_window_range, false),
  (`Ordinary69.Prefix64Window.window_source_subset, ``Ordinary69.FinalClosure03ContractCheck.expected_window_subset, false),
  (`Ordinary69.HybridSource.actual_middle_le_window, ``Ordinary69.FinalClosure03ContractCheck.expected_middle_source, false),
  (`Ordinary69.Prefix64Level3_000.finite_source_sum, ``Ordinary69.FinalClosure03ContractCheck.expected_level3, false),
  (`Ordinary69.Tail65.actual_half_normalized_tail_le, ``Ordinary69.FinalClosure03ContractCheck.expected_tail, false),
  (`Ordinary69.RescaledSifted.normalized_sifted_lower_999462, ``Ordinary69.FinalClosure03ContractCheck.expected_sifted, false),
  (`Ordinary69.SquareAssembly.normalized_square_add_deletion_lt, ``Ordinary69.FinalClosure03ContractCheck.expected_square, false),
  (`Ordinary69.Prefix64ActualWindow.actual_prefix_upper, ``Ordinary69.FinalClosure03ContractCheck.expected_prefix, false),
  (`Ordinary69.Prefix64MiddleClosure02.actual_full_window_upper, ``Ordinary69.FinalClosure03ContractCheck.expected_full_window, false),
  (`Ordinary69.Prefix64MiddleClosure02.actual_middle_upper, ``Ordinary69.FinalClosure03ContractCheck.expected_actual_middle, false),
  (`Ordinary69.Cell69SourceClosure02.fixed_budget_margin, ``Ordinary69.FinalClosure03ContractCheck.expected_fixed_budget_margin, false),
  (`Ordinary69.Cell69SourceClosure02.actual_ordinary_lower, ``Ordinary69.FinalClosure03ContractCheck.expected_actual_ordinary, false),
  (`Ordinary69.Cell69SourceClosure02.cell69_strategy, ``Ordinary69.FinalClosure03ContractCheck.expected_cell_strategy, false),
  (`Ordinary69.Cell69SourceClosure02.cell69_cutoffs, ``Ordinary69.FinalClosure03ContractCheck.expected_cell_cutoffs, false),
  (`Ordinary69.Cell69SourceClosure02.cell69_at_original_index, ``Ordinary69.FinalClosure03ContractCheck.expected_cell_index, false),
  (`Ordinary69.Cell69SourceClosure02.cell69_mem_paperCells, ``Ordinary69.FinalClosure03ContractCheck.expected_cell_mem, false),
  (`Ordinary69.Cell69SourceClosure02.cell69_source_ordinary_lower, ``Ordinary69.FinalClosure03ContractCheck.expected_cell_source, false),
  (`Ordinary69.Cell69SourceClosure02.original_index_source_ordinary_lower, ``Ordinary69.FinalClosure03ContractCheck.expected_index_source, false)]

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let canonical := `Section4Integration.CheckedGRH.manuscript_grh
  let legacy := `ChenSections.manuscript_grh
  let grhFamily := fun (name : Name) => Id.run do
    let mut n := name
    while n != .anonymous do
      match n with
      | .anonymous => pure ()
      | .str p s =>
        if (s.splitOn "grh").length > 1 || (s.splitOn "GRH").length > 1 || (s.splitOn "Grh").length > 1 || s.toLower == "grh" then
          return true
        n := p
      | .num p _ => n := p
    return false
  let some canonicalModule := env.getModuleIdx? `Section4Integration.CheckedGRH
    | throwError "Missing pinned canonical module"
  let some canonicalInfo := env.checked.get.find? canonical | throwError "Missing canonical"
  unless canonicalInfo.name == canonical && env.getModuleIdxFor? canonical == some canonicalModule do
    throwError "Canonical key/payload/owner mismatch"
  match canonicalInfo with
  | .thmInfo _ => pure ()
  | _ => throwError "Canonical must be a theorem"
  unless canonicalInfo.type == mkConst `ChenSections.GeneralizedRiemannHypothesis &&
      canonicalInfo.levelParams.isEmpty do
    throwError "Canonical raw type/universes differ"
  let some canonicalValue := canonicalInfo.value? (allowOpaque := true)
    | throwError "Missing canonical raw value"
  let legacyInfo := env.checked.get.find? legacy
  -- The canonical theorem itself has the old proof's payload. Only its exact
  -- native name AND pinned owner are exempt. Reject renamed same-type proofs
  -- and equal raw payloads, even when no legacy Name occurs among dependencies.
  let forbiddenAlias := fun (n : Name) (ci : ConstantInfo) =>
    n != canonical && (ci.name == legacy || ci.type == canonicalInfo.type ||
      ci.value? (allowOpaque := true) == some canonicalValue ||
      match legacyInfo with
      | none => false
      | some old => ci.type == old.type ||
          (old.value? (allowOpaque := true)).any (fun v => ci.value? (allowOpaque := true) == some v))
  unless !(grhFamily `Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl) &&
      grhFamily `New.grh && grhFamily `Foo.CheckedGRH &&
      grhFamily `Foo.Grh.alias && grhFamily `Foo.grh_alias do
    throwError "GRH_NAME_CLASSIFIER_REGRESSION"
  let expectedGrh : Array Name := #[
    `New.grh,
    `New.grh._proof_1_1, `New.grh._proof_1_2, `New.grh._proof_1_3,
    `New.grh._proof_1_4, `New.grh._proof_1_5, `New.grh._proof_1_6,
    `Section4Integration.CheckedGRH.manuscript_grh]
  unless ordinary69FinalClosure03ExactContracts.length == 56 do
    throwError "Expected 56 independent literal contracts"
  let definitionCount := (ordinary69FinalClosure03ExactContracts.filter
    (fun (_, _, isDefinition) => isDefinition)).length
  unless definitionCount == 33 do
    throwError "Expected 33 raw definition contracts"
  let mut targets : NameSet := {}
  let mut specifications : NameSet := {}
  for (target, expected, isDefinition) in ordinary69FinalClosure03ExactContracts do
    if targets.contains target then throwError "Duplicate literal target {target}"
    if specifications.contains expected then throwError "Duplicate specification {expected}"
    targets := targets.insert target
    specifications := specifications.insert expected
    let some t := env.checked.get.find? target | throwError "Missing raw target {target}"
    let some e := env.checked.get.find? expected | throwError "Missing raw specification {expected}"
    let some tv := env.find? target | throwError "Missing visible target {target}"
    let some ev := env.find? expected | throwError "Missing visible specification {expected}"
    unless t.type == tv.type && t.levelParams == tv.levelParams do
      throwError "Visible/raw target type or levels disagree {target}"
    unless e.type == ev.type && e.levelParams == ev.levelParams do
      throwError "Visible/raw specification type or levels disagree {expected}"
    unless t.type == e.type && t.levelParams == e.levelParams do
      throwError "Literal raw type/levels mismatch {target}"
    -- No isDefEq, whnf, simp, or target-derived type is used for this comparison.
    if isDefinition then
      match t, e, tv, ev with
      | .defnInfo _, .defnInfo _, .defnInfo _, .defnInfo _ => pure ()
      | _, _, _, _ => throwError "Literal definition kind mismatch {target}"
      let some v := t.value? (allowOpaque := true) | throwError "No raw definition body {target}"
      let some w := e.value? (allowOpaque := true) | throwError "No literal definition body {expected}"
      unless v == w do throwError "Literal raw definition value mismatch {target}"
    else
      match t, e, tv, ev with
      | .thmInfo _, .thmInfo _, .thmInfo _, .thmInfo _ => pure ()
      | _, _, _, _ => throwError "Literal theorem kind mismatch {target}"
      unless (t.value? (allowOpaque := true)).isSome &&
          (e.value? (allowOpaque := true)).isSome do
        throwError "Missing theorem proof body {target}"
    unless t.value? (allowOpaque := true) == tv.value? (allowOpaque := true) &&
        e.value? (allowOpaque := true) == ev.value? (allowOpaque := true) do
      throwError "Visible/raw body disagreement {target}"
    logInfo m!"EXACT_RAW_CONTRACT {target} specification={expected} definition={isDefinition}"

  let storedModules : Array (Name × Array Name) := #[
    (`Ordinary69.Prefix64ActualWindow, #[`Ordinary69.Prefix64ActualWindow.actual_prefix_upper]),
    (`Ordinary69.Prefix64MiddleClosure02, #[`Ordinary69.Prefix64MiddleClosure02.middleBound, `Ordinary69.Prefix64MiddleClosure02.actual_full_window_upper, `Ordinary69.Prefix64MiddleClosure02.actual_middle_upper]),
    (`Ordinary69.Cell69SourceClosure02, #[`Ordinary69.Cell69SourceClosure02.cell69, `Ordinary69.Cell69SourceClosure02.fixed_budget_margin, `Ordinary69.Cell69SourceClosure02.actual_ordinary_lower, `Ordinary69.Cell69SourceClosure02.cell69_strategy, `Ordinary69.Cell69SourceClosure02.cell69_cutoffs, `Ordinary69.Cell69SourceClosure02.cell69_at_original_index, `Ordinary69.Cell69SourceClosure02.cell69_mem_paperCells, `Ordinary69.Cell69SourceClosure02.cell69_source_ordinary_lower, `Ordinary69.Cell69SourceClosure02.original_index_source_ordinary_lower])]
  let mut stored : Array Name := #[]
  for (modName, required) in storedModules do
    let some idx := env.getModuleIdx? modName | throwError "Missing owned module {modName}"
    -- Module ownership, NOT namespace/prefix inference. Includes private and
    -- compiler-generated constants regardless of spelling and reachability.
    let owned := env.constants.fold (init := #[]) fun out n _ =>
      if env.getModuleIdxFor? n == some idx then out.push n else out
    for n in required do
      unless owned.contains n && targets.contains n do
        throwError "Missing owned public literal contract {modName}: {n}"
    for n in owned.qsort Name.lt do logInfo m!"OWNED_DECL {modName} {n}"
    logInfo m!"OWNED_COUNT {modName} {owned.size}"
    stored := stored ++ owned
  let self := env.constants.fold (init := #[]) fun out n _ =>
    if (env.getModuleIdxFor? n).isNone then out.push n else out
  for n in specifications.toArray do
    unless self.contains n do throwError "Literal specification is not self-owned {n}"
  for n in self.qsort Name.lt do logInfo m!"SELF_DECL {n}"
  logInfo m!"SELF_COUNT {self.size}"
  let mut rootSet : NameSet := targets
  for n in stored ++ self do rootSet := rootSet.insert n
  let roots := rootSet.toArray.qsort Name.lt
  for n in stored ++ self do
    let some ci := env.checked.get.find? n | throwError "Missing raw owned/self declaration {n}"
    let some visible := env.find? n | throwError "Missing visible owned/self declaration {n}"
    unless ci.type == visible.type && ci.levelParams == visible.levelParams &&
        ci.value? (allowOpaque := true) == visible.value? (allowOpaque := true) do
      throwError "Owned/self visible/raw identity disagreement {n}"
    match ci with
    | .axiomInfo _ => throwError "New owned/self axiom {n}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial owned/self declaration {n}"
    let ax ← collectAxioms n
    unless ax.all (allowed.contains ·) do throwError "Nonstandard owned/self axioms {n}: {ax}"
    logInfo m!"OWNED_SELF_AXIOMS {n} {ax}"

  -- Independent canonical baseline. Do not manufacture the main GRH set by
  -- adding the canonical root to the main roots. Inspect it separately.
  let mut canonicalTodo : Array Name := #[`Section4Integration.CheckedGRH.manuscript_grh]
  let mut canonicalSeen : NameSet := {}
  let mut canonicalGrh : NameSet := {}
  while !canonicalTodo.isEmpty do
    let n := canonicalTodo.back!
    canonicalTodo := canonicalTodo.pop
    if canonicalSeen.contains n then continue
    canonicalSeen := canonicalSeen.insert n
    let some ci := env.checked.get.find? n | throwError "Missing canonical raw dependency {n}"
    unless ci.name == n do throwError "RAW_KEY_PAYLOAD_ALIAS {n}"
    if forbiddenAlias n ci then throwError "LEGACY_OR_EQUAL_PAYLOAD_GRH_ALIAS {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial canonical dependency {n}"
    if n == `ChenSections.manuscript_grh then throwError "Legacy GRH in canonical baseline"
    if grhFamily n then
      unless expectedGrh.contains n do throwError "Unapproved canonical GRH name {n}"
      canonicalGrh := canonicalGrh.insert n
    let mut deps := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then deps := deps ++ v.getUsedConstants
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do throwError "Nonstandard canonical axiom {n}"
    | .inductInfo v => deps := deps ++ v.ctors.toArray
    | _ => pure ()
    canonicalTodo := canonicalTodo ++ deps
  unless canonicalGrh.toArray.qsort Name.lt == expectedGrh.qsort Name.lt do
    throwError "Independent canonical baseline is not the exact eight names"
  logInfo m!"CANONICAL_BASELINE nodes={canonicalSeen.toArray.size} grh={canonicalGrh.toArray.qsort Name.lt}"

  -- Raw graph of ALL roots, not only exported statements. List-based reverse
  -- edges change storage cost only; each original dependency edge is retained.
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut grh : NameSet := {}
  let mut reverse : NameMap (List Name) := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "Missing raw dependency {n}"
    unless ci.name == n do throwError "RAW_KEY_PAYLOAD_ALIAS {n}"
    if forbiddenAlias n ci then throwError "LEGACY_OR_EQUAL_PAYLOAD_GRH_ALIAS {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial raw dependency {n}"
    if n == `ChenSections.manuscript_grh then throwError "Legacy GRH dependency {n}"
    if grhFamily n then
      unless expectedGrh.contains n do throwError "Noncanonical GRH dependency {n}"
      grh := grh.insert n
    let mut deps := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then deps := deps ++ v.getUsedConstants
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do throwError "Nonstandard raw axiom {n}"
      axioms := axioms.insert n
    | .inductInfo v => deps := deps ++ v.ctors.toArray
    | _ => pure ()
    for dep in deps do
      reverse := reverse.insert dep (n :: (reverse.find? dep).getD [])
    todo := todo ++ deps
  unless grh.toArray.qsort Name.lt == canonicalGrh.toArray.qsort Name.lt do
    throwError "Main raw GRH names differ from independently traversed canonical baseline"
  unless axioms.toArray.qsort Name.lt == allowed.qsort Name.lt do
    throwError "Main raw axioms are not exactly the three standard axioms"

  -- Exact names, never module-based permission. The ten genuine analytic roots
  -- and their ten independently typed specifications are the entire allowlist.
  let analytic : Array Name := #[
    `Ordinary69.Prefix64Level3_000.finite_source_sum,
    `Ordinary69.Tail65.actual_half_normalized_tail_le,
    `Ordinary69.RescaledSifted.normalized_sifted_lower_999462,
    `Ordinary69.SquareAssembly.normalized_square_add_deletion_lt,
    `Ordinary69.Prefix64ActualWindow.actual_prefix_upper,
    `Ordinary69.Prefix64MiddleClosure02.actual_full_window_upper,
    `Ordinary69.Prefix64MiddleClosure02.actual_middle_upper,
    `Ordinary69.Cell69SourceClosure02.actual_ordinary_lower,
    `Ordinary69.Cell69SourceClosure02.cell69_source_ordinary_lower,
    `Ordinary69.Cell69SourceClosure02.original_index_source_ordinary_lower,
    ``Ordinary69.FinalClosure03ContractCheck.expected_level3,
    ``Ordinary69.FinalClosure03ContractCheck.expected_tail,
    ``Ordinary69.FinalClosure03ContractCheck.expected_sifted,
    ``Ordinary69.FinalClosure03ContractCheck.expected_square,
    ``Ordinary69.FinalClosure03ContractCheck.expected_prefix,
    ``Ordinary69.FinalClosure03ContractCheck.expected_full_window,
    ``Ordinary69.FinalClosure03ContractCheck.expected_actual_middle,
    ``Ordinary69.FinalClosure03ContractCheck.expected_actual_ordinary,
    ``Ordinary69.FinalClosure03ContractCheck.expected_cell_source,
    ``Ordinary69.FinalClosure03ContractCheck.expected_index_source]
  for n in analytic do
    unless rootSet.contains n do throwError "Missing explicitly approved analytic root {n}"
  let mut reaches : Array NameSet := #[]
  for g in expectedGrh do
    let mut pending := #[g]
    let mut reached : NameSet := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if reached.contains n then continue
      reached := reached.insert n
      for parent in (reverse.find? n).getD [] do pending := pending.push parent
    reaches := reaches.push reached
  let mut pureCount : Nat := 0
  let mut analyticCount : Nat := 0
  for n in roots do
    let count := (reaches.filter (fun reach => reach.contains n)).size
    if analytic.contains n then
      unless count == expectedGrh.size do
        throwError "Analytic root lacks exact canonical8 closure {n}: {count}"
      analyticCount := analyticCount + 1
      logInfo m!"ROOT_POLICY {n} CANONICAL8"
    else
      unless count == 0 do
        throwError "Pure/unclassified owned, private, or specification root reaches GRH {n}: {count}"
      pureCount := pureCount + 1
      logInfo m!"ROOT_POLICY {n} ZERO_GRH"
  unless analyticCount == 20 do throwError "Analytic allowlist count drift"
  logInfo m!"RAW_CLOSURE roots={roots.size} nodes={seen.toArray.size} axioms={axioms.toArray.qsort Name.lt} grh={grh.toArray.qsort Name.lt}"
  logInfo m!"PER_ROOT_POLICY zero={pureCount} canonical8={analyticCount}"
  logInfo "AUDIT_CHECK_COMPLETED: compilation of this checker is not a cell acceptance receipt"
  logInfo "COMPLETED_CELLS_ADDED 0"

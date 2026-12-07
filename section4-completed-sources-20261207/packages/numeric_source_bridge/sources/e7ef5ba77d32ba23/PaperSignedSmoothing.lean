import Section4Integration.ParametricSourceTriples
import Section4Integration.RosserProductionUpperSmoothing

/-!
Actual source families bounded by full, signed upper-Rosser sums with two
asymmetric prime ramps. All enlarged windows retain Coprime N and both wings.
The signed divisor sum is aggregated BEFORE support enlargement. This is a
finite source bridge, not a scalar budget or a principal/character estimate.
The two ramps here have the literal sharp-family plateaux; complementary
short/long regrouping is a separate interface, not asserted by this file.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Section4Integration.PaperSignedSmoothing
open scoped BigOperators Classical
open Section4 Section4.Strategy Section4.ConvertedMajorant Section4.TriangularMajorant
open Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration Section4Integration.TriangularTriple
open Section4Integration.PrimeWindowPlateau Section4Integration.PrimeWindowRampContract
open Section4Integration.SourcePrimeTriples
open Section4Integration.RosserProductionUpperSmoothing
noncomputable section

/-- Only smoothing parameters. No estimate or numerical budget is stored. -/
structure Widths where
  rLeft : ℝ
  rRight : ℝ
  sLeft : ℝ
  sRight : ℝ

def Widths.Valid (w : Widths) : Prop :=
  0 < w.rLeft ∧ 0 < w.rRight ∧ 0 < w.sLeft ∧ 0 < w.sRight

/-- The genuine asymmetric prime support including both boundary wings. -/
def rampPrimes (N : ℕ) (a b A U : ℝ) : Finset ℕ :=
  primeWindow N a A (U+b-a)

@[simp] theorem mem_rampPrimes {N p : ℕ} {a b A U : ℝ} :
    p ∈ rampPrimes N a b A U ↔
      p.Prime ∧ p.Coprime N ∧ A-a ≤ Real.log (p:ℝ) ∧ Real.log (p:ℝ) ≤ U+b := by
  simp only [rampPrimes, mem_primeWindow, sub_add_cancel]

theorem original_mem_rampPrimes {N p : ℕ} {a b A U : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hc : p.Coprime N)
    (hl : A ≤ Real.log (p:ℝ)) (hu : Real.log (p:ℝ) ≤ U) :
    p ∈ rampPrimes N a b A U :=
  mem_rampPrimes.mpr ⟨hp,hc,by linarith,by linarith⟩

/-- Bool selects the actual source majorant, not a common substituted kernel. -/
def productWeight (quadratic : Bool) (J N : ℕ) (b δ c : ℝ)
    (t : ℕ × ℕ × ℕ) : ℝ :=
  if quadratic then clippedWeight J b (((t.1*t.2.1*t.2.2:ℕ):ℝ)/(N:ℝ))
  else Wstar δ c J (((t.1*t.2.1*t.2.2:ℕ):ℝ)/(N:ℝ))

/-- Precisely the known validity conditions for each source majorant. -/
def KernelValid (quadratic : Bool) (J : ℕ) (b c : ℝ) : Prop :=
  if quadratic then 0 < b ∧ Section4.ConvertedMajorant.harmonic J ≤ b
  else 0 ≤ c ∧ c ≤ Real.log 2/b ∧ (J:ℝ)*c ≤ 1

theorem productWeight_nonneg (quadratic : Bool) (J N : ℕ) {b δ c : ℝ}
    (hδ : 0 < δ) (hv : KernelValid quadratic J b c) (t : ℕ × ℕ × ℕ) :
    0 ≤ productWeight quadratic J N b δ c t := by
  cases quadratic
  · exact Wstar_nonneg hδ hv.1 hv.2.2
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact clippedWeight_nonneg J hv.1 hv.2 _

/-- Literal r/s plateaux determined by the original sharp family. -/
def rampWeight (medium long : Bool) (w : Widths) (b δ z y : ℝ)
    (t : ℕ × ℕ × ℕ) : ℝ :=
  asymmetricG w.rLeft w.rRight (Real.log y)
    (Real.log (familyShortCap medium b δ z y)) (Real.log (t.2.1:ℝ)) *
  asymmetricG w.sLeft w.sRight (windowLower medium long b δ z y)
    (windowUpper medium long b δ z y) (Real.log (t.2.2:ℝ))

theorem rampWeight_nonneg (medium long : Bool) (w : Widths) (b δ z y : ℝ)
    (t : ℕ × ℕ × ℕ) : 0 ≤ rampWeight medium long w b δ z y t :=
  mul_nonneg (asymmetricG_nonneg _ _ _ _ _) (asymmetricG_nonneg _ _ _ _ _)

/-- Full finite support: no wing and no N-coprimality test is removed. -/
def smoothCarrier (medium long : Bool) (w : Widths) (N : ℕ) (b δ z y : ℝ) :
    Finset (ℕ × ℕ × ℕ) :=
  firstPrimes medium N b δ z y ×ˢ
    (rampPrimes N w.rLeft w.rRight (Real.log y)
      (Real.log (familyShortCap medium b δ z y)) ×ˢ
    rampPrimes N w.sLeft w.sRight (windowLower medium long b δ z y)
      (windowUpper medium long b δ z y))

theorem source_geometry (medium long : Bool) (w : Widths) (hw : w.Valid)
    {N T : ℕ} {b δ z y : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hz : 0 < z)
    (hzy : z < y) (hb : Real.log (N:ℝ) ≤ b) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ sharpFamily medium long N z y T (familyShortCap medium b δ z y)) :
    t ∈ smoothCarrier medium long w N b δ z y ∧
      rampWeight medium long w b δ z y t = 1 := by
  obtain ⟨p,hp,htp⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hq,hr,hs,hhead,hqR,hyr,hrR,_,_,_,_,_,hprod⟩ := orderedFamily_properties htp
  obtain ⟨hcq,hcr,hcs⟩ := tripleFactors_coprime (Finset.mem_filter.mp hp).1 hprod
  have hrl : Real.log y ≤ Real.log (t.2.1:ℝ) :=
    (Real.log_lt_log (hz.trans hzy) hyr).le
  have hru : Real.log (t.2.1:ℝ) ≤ Real.log (familyShortCap medium b δ z y) :=
    Real.log_le_log (by exact_mod_cast hr.pos) hrR
  have hslog := source_orderedFamily_window hN hδ hz hzy hb htp
  have hqmem : t.1 ∈ firstPrimes medium N b δ z y :=
    Finset.mem_filter.mpr ⟨mem_boundedPrimes.mpr ⟨hq,hcq,hqR⟩,hhead⟩
  refine ⟨Finset.mem_product.mpr ⟨hqmem,Finset.mem_product.mpr ⟨?_,?_⟩⟩,?_⟩
  · exact original_mem_rampPrimes hw.1 hw.2.1 hr hcr hrl hru
  · exact original_mem_rampPrimes hw.2.2.1 hw.2.2.2 hs hcs hslog.1 hslog.2
  · simp only [rampWeight, asymmetricG_one hw.1 hw.2.1 hrl hru,
      asymmetricG_one hw.2.2.1 hw.2.2.2 hslog.1 hslog.2, one_mul]

/-- Nonnegativity is for the complete signed sum, never for individual lambda. -/
def smoothSummand (quadratic medium long : Bool) (w : Widths)
    (cost : ℕ → ℕ) (k : ℕ) (ps : List ℕ) (J N : ℕ) (b δ c z y : ℝ)
    (t : ℕ × ℕ × ℕ) : ℝ :=
  (productWeight quadratic J N b δ c t * rampWeight medium long w b δ z y t) *
    integerUpper cost k ps ((N:ℤ)-(t.1*t.2.1*t.2.2:ℕ))

theorem smoothSummand_nonneg (quadratic medium long : Bool) (w : Widths)
    {ps : List ℕ} (hnd : ps.Nodup) (hp : PrimeTable ps) (cost : ℕ → ℕ)
    (ho : CostOrdered cost ps) (k J N : ℕ) {b δ c z y : ℝ}
    (hδ : 0 < δ) (hv : KernelValid quadratic J b c) (t : ℕ × ℕ × ℕ) :
    0 ≤ smoothSummand quadratic medium long w cost k ps J N b δ c z y t :=
  mul_nonneg (mul_nonneg (productWeight_nonneg quadratic J N hδ hv t)
    (rampWeight_nonneg medium long w b δ z y t)) (integerUpper_nonneg hnd hp cost ho k _)

/-- A finite, computable-in-principle expression, not a free envelope. -/
def smoothFamily (quadratic medium long : Bool) (w : Widths) (cost : ℕ → ℕ)
    (k : ℕ) (ps : List ℕ) (J N : ℕ) (b δ c z y : ℝ) : ℝ :=
  (∑ t ∈ smoothCarrier medium long w N b δ z y,
    smoothSummand quadratic medium long w cost k ps J N b δ c z y t) /
      familyDenominator medium long

theorem familyCharge_le_smoothFamily (quadratic medium long : Bool) (w : Widths)
    (hw : w.Valid) {ps : List ℕ} (hnd : ps.Nodup) (hp : PrimeTable ps)
    (cost : ℕ → ℕ) (ho : CostOrdered cost ps) (k J : ℕ) {N T : ℕ}
    (hbound : ∀ p ∈ ps, p ≤ T) {b δ c z y : ℝ} (hN : 0 < N)
    (hδ : 0 < δ) (hz : 0 < z) (hzy : z < y) (hb : Real.log (N:ℝ) ≤ b)
    (hv : KernelValid quadratic J b c) :
    ParametricSourceTriples.familyCharge quadratic medium long N T b δ z y ≤
      Real.log (N:ℝ) * smoothFamily quadratic medium long w cost k ps J N b δ c z y := by
  let F := sharpFamily medium long N z y T (familyShortCap medium b δ z y)
  have hL : 0 ≤ Real.log (N:ℝ) := Real.log_natCast_nonneg N
  have hpoint : ∀ t ∈ F, Section4.primeWeight quadratic N (N-t.1*t.2.1*t.2.2) ≤
      Real.log (N:ℝ) * smoothSummand quadratic medium long w cost k ps J N b δ c z y t := by
    intro t ht
    have hg := source_geometry medium long w hw hN hδ hz hzy hb ht
    obtain ⟨p,hpm,htp⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hpr,hpp,hcop⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpm).1
    have hpN := Finset.mem_range.mp hpr
    have hprod := orderedFamily_product htp
    have he : N-t.1*t.2.1*t.2.2 = p := by omega
    have hTp : T < p := by exact_mod_cast (Finset.mem_filter.mp hpm).2
    have hratio : (((t.1*t.2.1*t.2.2:ℕ):ℝ)/(N:ℝ)) = complementRatio N p := by
      dsimp [complementRatio]; rw [hprod]
    have hmajor : Section4.primeWeight quadratic N p ≤
        Real.log (N:ℝ) * productWeight quadratic J N b δ c t := by
      cases quadratic
      · simpa only [productWeight, Bool.false_eq_true, ↓reduceIte, hratio] using
          linearPrimeWeight_le_Wstar J hδ hpp hpN hb hv.1 hv.2.1
      · simpa only [productWeight, ↓reduceIte, hratio] using
          quadraticPrimeWeight_le_clippedMajorant J hpp hpN hb
    have hsurvive : ∀ p ∈ ps, ¬(p:ℤ) ∣ (N:ℤ)-(t.1*t.2.1*t.2.2:ℕ) :=
      SourcePrimeRosser.prime_complement_survives hp hbound (by rwa [he]) (by rwa [he])
    have hone : 1 ≤ integerUpper cost k ps ((N:ℤ)-(t.1*t.2.1*t.2.2:ℕ)) := by
      simpa only [integerUpper, ite_eq_left hsurvive] using SourcePrimeRosser.integer_indicator_le hnd hp cost ho k
        ((N:ℤ)-(t.1*t.2.1*t.2.2:ℕ))
    rw [he]
    apply hmajor.trans
    simp only [smoothSummand, hg.2, mul_one]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (productWeight_nonneg quadratic J N hδ hv t) hone) hL
  have hsub : F ⊆ smoothCarrier medium long w N b δ z y :=
    fun t ht => (source_geometry medium long w hw hN hδ hz hzy hb ht).1
  have hsum : (∑ t ∈ F, Section4.primeWeight quadratic N (N-t.1*t.2.1*t.2.2)) ≤
      Real.log (N:ℝ) * ∑ t ∈ smoothCarrier medium long w N b δ z y,
        smoothSummand quadratic medium long w cost k ps J N b δ c z y t := calc
    _ ≤ ∑ t ∈ F, Real.log (N:ℝ) *
        smoothSummand quadratic medium long w cost k ps J N b δ c z y t :=
      Finset.sum_le_sum hpoint
    _ = Real.log (N:ℝ) * ∑ t ∈ F,
        smoothSummand quadratic medium long w cost k ps J N b δ c z y t :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun t _ _ => smoothSummand_nonneg quadratic medium long w hnd hp cost ho k J N hδ hv t)) hL
  simpa only [ParametricSourceTriples.familyCharge, smoothFamily, F, mul_div_assoc] using
    div_le_div_of_nonneg_right hsum (familyDenominator_pos medium long).le

/-- Each divisor retains its sign; all supports and integer complements are identical. -/
def progressionFamily (quadratic medium long : Bool) (w : Widths) (d J N : ℕ)
    (b δ c z y : ℝ) : ℝ :=
  (∑ t ∈ smoothCarrier medium long w N b δ z y,
    if (d:ℤ) ∣ (N:ℤ)-(t.1*t.2.1*t.2.2:ℕ) then
      productWeight quadratic J N b δ c t * rampWeight medium long w b δ z y t else 0) /
      familyDenominator medium long

theorem smoothFamily_eq_signedProgressions (quadratic medium long : Bool) (w : Widths)
    (cost : ℕ → ℕ) (k : ℕ) (ps : List ℕ) (J N : ℕ) (b δ c z y : ℝ) :
    smoothFamily quadratic medium long w cost k ps J N b δ c z y =
      ∑ d ∈ divisorSet ps, (lambda cost true k ps d:ℝ) *
        progressionFamily quadratic medium long w d J N b δ c z y := by
  simp only [smoothFamily, smoothSummand, integerUpper, Finset.mul_sum,
    progressionFamily, ← Finset.sum_div, ← mul_div_assoc]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro t ht
  split_ifs <;> ring


/-- Positivity is proved only after the entire signed Rosser sum is formed. -/
theorem smoothFamily_nonneg (quadratic medium long : Bool) (w : Widths)
    {ps : List ℕ} (hnd : ps.Nodup) (hp : PrimeTable ps) (cost : ℕ → ℕ)
    (ho : CostOrdered cost ps) (k J N : ℕ) {b δ c z y : ℝ}
    (hδ : 0 < δ) (hv : KernelValid quadratic J b c) :
    0 ≤ smoothFamily quadratic medium long w cost k ps J N b δ c z y :=
  div_nonneg (Finset.sum_nonneg (fun t _ =>
    smoothSummand_nonneg quadratic medium long w hnd hp cost ho k J N hδ hv t))
    (familyDenominator_pos medium long).le

/-- Finite smoothing/table parameters only; there is no analytic budget field. -/
structure FamilyRecipe where
  widths : Widths
  cost : ℕ → ℕ
  cap : ℕ
  primes : List ℕ
  degree : ℕ
  linearScale : ℝ

/-- Actual table and kernel hypotheses, not caller-supplied bounds on a sum. -/
structure FamilyRecipe.Valid (r : FamilyRecipe) (quadratic : Bool) (T : ℕ) (b : ℝ) : Prop where
  widths : r.widths.Valid
  nodup : r.primes.Nodup
  primes : PrimeTable r.primes
  ordered : CostOrdered r.cost r.primes
  bound : ∀ p ∈ r.primes, p ≤ T
  kernel : KernelValid quadratic r.degree b r.linearScale

def FamilyRecipe.smooth (r : FamilyRecipe) (quadratic medium long : Bool)
    (N : ℕ) (b δ z y : ℝ) : ℝ :=
  smoothFamily quadratic medium long r.widths r.cost r.cap r.primes r.degree N
    b δ r.linearScale z y

/-- All four original family denominators remain inside their respective sums. -/
def fourFamilySmooth (quadratic : Bool) (r : Bool → Bool → FamilyRecipe)
    (N : ℕ) (b δ z y : ℝ) : ℝ :=
  ((r true false).smooth quadratic true false N b δ z y +
   (r true true).smooth quadratic true true N b δ z y) +
  ((r false false).smooth quadratic false false N b δ z y +
   (r false true).smooth quadratic false true N b δ z y)

/-- The four-family total is exactly a signed progression sum, without abs(lambda). -/
theorem fourFamilySmooth_eq_signedProgressions (quadratic : Bool)
    (r : Bool → Bool → FamilyRecipe) (N : ℕ) (b δ z y : ℝ) :
    fourFamilySmooth quadratic r N b δ z y =
      ∑ m : Bool, ∑ l : Bool, ∑ d ∈ divisorSet (r m l).primes,
        (lambda (r m l).cost true (r m l).cap (r m l).primes d : ℝ) *
          progressionFamily quadratic m l (r m l).widths d (r m l).degree N
            b δ (r m l).linearScale z y := by
  simp only [fourFamilySmooth, FamilyRecipe.smooth,
    smoothFamily_eq_signedProgressions, Fintype.sum_bool]
  ring

theorem fourFamilyCharge_le_smooth (quadratic : Bool) (r : Bool → Bool → FamilyRecipe)
    {N T : ℕ} {b δ z y : ℝ} (hN : 0 < N) (hδ : 0 < δ)
    (hz : 0 < z) (hzy : z < y) (hb : Real.log (N:ℝ) ≤ b)
    (hr : ∀ m l, (r m l).Valid quadratic T b) :
    ParametricSourceTriples.fourFamilyCharge quadratic N T b δ z y ≤
      Real.log (N:ℝ) * fourFamilySmooth quadratic r N b δ z y := by
  have hf (m l : Bool) :
      ParametricSourceTriples.familyCharge quadratic m l N T b δ z y ≤
        Real.log (N:ℝ) * (r m l).smooth quadratic m l N b δ z y :=
    familyCharge_le_smoothFamily quadratic m l (r m l).widths (hr m l).widths
      (hr m l).nodup (hr m l).primes (r m l).cost (hr m l).ordered
      (r m l).cap (r m l).degree (hr m l).bound hN hδ hz hzy hb (hr m l).kernel
  calc
    _ ≤ (Real.log (N:ℝ) * (r true false).smooth quadratic true false N b δ z y +
         Real.log (N:ℝ) * (r true true).smooth quadratic true true N b δ z y) +
        (Real.log (N:ℝ) * (r false false).smooth quadratic false false N b δ z y +
         Real.log (N:ℝ) * (r false true).smooth quadratic false true N b δ z y) :=
      add_le_add (add_le_add (hf true false) (hf true true))
        (add_le_add (hf false false) (hf false true))
    _ = _ := by unfold fourFamilySmooth; ring

/-- The actual source sum, including the genuine small-prime deletion charge. -/
theorem positiveTripleSum_le_smooth (quadratic : Bool) (r : Bool → Bool → FamilyRecipe)
    {N T : ℕ} {b δ z y : ℝ} (hN : 0 < N) (hδ : 0 < δ)
    (hz : 0 < z) (hzy : z < y) (hb : Real.log (N:ℝ) ≤ b)
    (hr : ∀ m l, (r m l).Valid quadratic T b) :
    positiveTripleSum quadratic N z y ≤ Real.log (N:ℝ)*(T:ℝ) +
      Real.log (N:ℝ) * fourFamilySmooth quadratic r N b δ z y :=
  (ParametricSourceTriples.positiveTripleSum_le_four quadratic N T hN hδ hz hzy hb).trans
    (add_le_add (le_refl _) (fourFamilyCharge_le_smooth quadratic r hN hδ hz hzy hb hr))

/-- Every paper cell uses its original Bool, endpoints and cutoffs. -/
theorem paperFourFamilyCharge_le_smooth (c : Cell) (hc : c ∈ paperCells)
    (r : Bool → Bool → FamilyRecipe) (N T : ℕ) (hcell : InCell c N)
    {δ : ℝ} (hδ : 0 < δ) (hr : ∀ m l, (r m l).Valid (quadraticCell c) T (cellUpper c)) :
    ParametricSourceTriples.paperFourFamilyCharge c N T δ ≤
      Real.log (N:ℝ) * fourFamilySmooth (quadraticCell c) r N
        (cellUpper c) δ (paperZ c) (paperY c) := by
  have hN := nat_pos_of_log_ge_43
    (OrdinarySourceParameters.paper_parameter_domain c hc N hcell).2.2.1
  exact fourFamilyCharge_le_smooth (quadraticCell c) r hN hδ
    (lt_of_lt_of_le (by norm_num) (paperZ_ge_one c hc))
    (paperZ_lt_paperY c hc) (log_le_cellUpper hcell) hr

/-- No numerical closure is asserted: the RHS is the explicit finite signed sum. -/
theorem paper_normalized_le_smooth (c : Cell) (hc : c ∈ paperCells)
    (r : Bool → Bool → FamilyRecipe) (N T : ℕ) (hcell : InCell c N)
    {δ : ℝ} (hδ : 0 < δ) (hr : ∀ m l, (r m l).Valid (quadraticCell c) T (cellUpper c)) :
    positiveTripleSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) ≤
      (Real.log (N:ℝ)*(T:ℝ) + Real.log (N:ℝ) *
        fourFamilySmooth (quadraticCell c) r N (cellUpper c) δ (paperZ c) (paperY c)) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  have hN := nat_pos_of_log_ge_43
    (OrdinarySourceParameters.paper_parameter_domain c hc N hcell).2.2.1
  exact (ParametricSourceTriples.paper_source_triple_reduction c hc N T hcell hδ).trans
    (div_le_div_of_nonneg_right
      (add_le_add (le_refl _) (paperFourFamilyCharge_le_smooth c hc r N T hcell hδ hr))
      (normalizingMass_pos (quadraticCell c) hN (paperZ c)).le)

end
end Section4Integration.PaperSignedSmoothing

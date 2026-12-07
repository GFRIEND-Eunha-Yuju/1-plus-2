import Section4Integration.Run5NextAverageTransfer
import Section4Integration.Run5NextQMomentRational
import Section4Integration.Run5NextKernelBinding
import Section4Integration.Run5NextMeanLedger

/-! Actual conductor-fibre square bounds at the original cell 5. -/
namespace Section4Integration.Run5NextSquareFee
open Section4 Section4.RosserArithmetic Run5NextParameterBridge
open Run1OwnedGroups Run1SignedEnvelope FirstCellCharacterAverage FirstCellConductorProducts
open Run5NextAverageTransfer Run5NextQMomentRational Run5NextKernelBinding Run5NextMeanIntegral
open FirstCellSignedCumulativeCertificate (config)
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem sqrt_product_le {x y : ℝ} {q r u : ℚ}
    (hx : x ≤ (q:ℝ)) (hy : y ≤ (r:ℝ))
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hu2 : q*r ≤ u^2) :
    Real.sqrt x * Real.sqrt y ≤ (u:ℝ) := by
  calc
    _ ≤ Real.sqrt (q:ℝ) * Real.sqrt (r:ℝ) :=
      mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((q:ℝ)*(r:ℝ)) :=
      (Real.sqrt_mul (by exact_mod_cast hq) _).symm
    _ ≤ (u:ℝ) := Real.sqrt_le_iff.mpr
      ⟨by exact_mod_cast hu, by exact_mod_cast hu2⟩

theorem actual_squareFactor_le (N : ℕ) (i : Fin 1) (j : Fin 5)
    (Q : Finset ℕ) (hQ : Q ⊆ ownedQ N (sourceIndex i) j)
    (ds : List ℕ) (hn : ds.Nodup) (hp : PrimeTable ds)
    (v : ℚ) (hv : 0 ≤ v) (hv2 : (primitiveCount ds:ℚ)*qVariance j ds ≤ v^2) :
    squareFactor N i j Q hQ ds.prod ≤ (v:ℝ) := by
  apply sqrt_product_le (q := (primitiveCount ds:ℚ))
    (r := qVariance j ds) ?_ (actual_q_variance_le N i j Q hQ ds hn hp) (by positivity) hv hv2
  rw [conductorFibre_card_eq hn hp]
  simp only [Rat.cast_natCast, le_refl]

theorem squareFee_le (N : ℕ) (i : Fin 1) (j : Fin 5)
    (Q : Finset ℕ) (hQ : Q ⊆ ownedQ N (sourceIndex i) j)
    (ds : List ℕ) (hn : ds.Nodup) (hp : PrimeTable ds)
    (hc : Certificate j) (hl : ∀ p ∈ ds, p ∈ FirstCellPrimeLogRational.primes)
    (v : ℚ) (hv : 0 ≤ v) (hv2 : (primitiveCount ds:ℚ)*qVariance j ds ≤ v^2) :
    squareFee N i j Q hQ ds.prod config ≤
      (v * squareKernel (aUpper j ds) (bUpper j):ℚ) := by
  have hs := actual_squareFactor_le N i j Q hQ ds hn hp v hv hv2
  have ha := averagedA_nonneg config ds.prod (sourceIndex i) j
  have hb := averagedB_nonneg config (sourceIndex i) j
  have hA := actual_aUpper i j hc ds hp hl
  have hB := (actual_mean_bounds i j hc ds.prod (prod_pos hp)).1
  have h := actual_square_kernel_le i (squareFactor N i j Q hQ ds.prod)
    (averagedA config ds.prod (sourceIndex i) j) (averagedB config (sourceIndex i) j)
    (squareFactor_nonneg N i j Q hQ ds.prod) ha hb
  apply h.trans
  have hAA := ha.trans hA
  have hBB := hb.trans hB
  have hvv : (0:ℝ) ≤ (v:ℝ) := Rat.cast_nonneg.mpr hv
  simp only [squareKernel, Rat.cast_mul, Rat.cast_add, Rat.cast_pow,
    Rat.cast_div, Rat.cast_ofNat]
  gcongr

theorem meanFee_le (N : ℕ) (i : Fin 1) (j : Fin 5) (Q : Finset ℕ)
    (ds : List ℕ) (hn : ds.Nodup) (hp : PrimeTable ds)
    (hc : Certificate j) (hl : ∀ p ∈ ds, p ∈ FirstCellPrimeLogRational.primes)
    (v : ℚ) (hv : 0 ≤ v) (hv2 : (primitiveCount ds:ℚ)*qVariance j ds ≤ v^2) :
    Run5NextMeanLedger.meanFee N i j Q ds.prod config ≤
      (v * squareKernel (aUpper j ds) (bUpper j):ℚ) :=
  (min_le_right _ _).trans (squareFee_le N i j _ Finset.inter_subset_right
    ds hn hp hc hl v hv hv2)

end
end Section4Integration.Run5NextSquareFee

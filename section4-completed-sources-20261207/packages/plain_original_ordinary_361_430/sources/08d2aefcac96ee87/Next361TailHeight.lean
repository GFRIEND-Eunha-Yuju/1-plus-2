import Section4.PlainCorrections60
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.Next361TailHeight
open scoped BigOperators Classical
open ChenSections LowerArithmetic LowerOrdinaryProof LowerRowProof Manuscript
open Section4Integration OrdinaryCorrections OrdinaryProgressions OrdinarySquareTail
open FirstCellPrimePowerNumerics PlainSquare60 PlainNumeric60 OrdinaryLowerParametric
open PlainCorrections60
noncomputable section

/-- A linear height bound for the actual square tail and unchanged deletion.
The denominator is the fixed reference mass; any later cutoff transport must
pay its genuine Euler survival factor. -/
theorem tail_deletion_lt {N : ℕ} {H : ℝ} (z : ℝ) (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ H) :
    (squareTail true N z squareCutoff + deletionLoss true N) /
      normalizingMass true N newZ < (H/63)*(3/10000:ℝ) := by
  have hn := OrdinaryLowerNumerical.positive_N N (by linarith)
  have hnr : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hH : 0 < H := by linarith
  have hl : 0 ≤ Real.log (N:ℝ) := by linarith
  have hs := QuadraticOddTail.tail_add_deletion_le hn he z squareCutoff
  have ht := square_reciprocal_le N z
  have hlr : Real.log N*squareTailReciprocal N z squareCutoff ≤ H*wheelBound :=
    (mul_le_mul_of_nonneg_left ht hl).trans
      (mul_le_mul_of_nonneg_right hhi (by norm_num [wheelBound]))
  have hroot := sqrt_upper N hlo
  have hend : (3/4:ℝ)*Real.log N*Real.sqrt N ≤ (3/4)*H*((N:ℝ)/7300000000000) := by
    exact mul_le_mul (by linarith) hroot (Real.sqrt_nonneg _) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hlr (show 0 ≤ (N:ℝ)/12 by positivity)
  have hm := mul_le_mul_of_nonneg_right (mass_lower N)
    (show 0 ≤ (H/63)*(3/10000:ℝ) by positivity)
  have hnum : (1/12:ℝ)*wheelBound+(3/4)/7300000000000 < (3/10000)/(63*46) := by
    norm_num [wheelBound]
  have hstrict := mul_lt_mul_of_pos_left hnum (mul_pos hnr hH)
  apply (div_lt_iff₀ (normalizingMass_pos true hn newZ)).mpr
  nlinarith only [hs,hend,h1,hm,hstrict]

#print axioms tail_deletion_lt
end
end Section4.Next361TailHeight

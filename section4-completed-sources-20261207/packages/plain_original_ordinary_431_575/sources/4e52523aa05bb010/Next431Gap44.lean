import Section4.Next431GapBase11
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
namespace Section4.Next431Gap44
open RosserMultiBin RosserLogBins RosserDensityGap PlainFiniteTableCertificate
noncomputable section
def S : ℤ := 10000000000000000000000000000
abbrev upper := Next431GapBase.upper_44
abbrev lower := Next431GapBase.lower_44
theorem actual_gap_le_integer (N : ℕ) (b : Bool) (k : Fin 321) :
    normalizedGap (logCost (1/8)) (fun p : ℕ => 1/((p:ℝ)-1)) b k
      (completePrimes N (1/8) 44) ≤ (literalTable 320 upper lower b k:ℝ)/S := by
  have h := PlainPrimeBins44.actual_gap_le_numeric N 44 320 (by decide) (by decide) b k
  rw [Next431GapBase.table_44] at h
  exact h
end
end Section4.Next431Gap44

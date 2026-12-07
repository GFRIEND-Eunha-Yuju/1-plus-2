import FirstCellQMomentCertificates
import TripleRun1QTail435

/-! Combine the frozen 133–405 certificates with Goodall's separately accepted
406–408 certificates. No integer prime-bin enumeration is repeated here. -/
namespace Section4Integration.Run1QTail408
open Section4Integration.TripleReciprocalBins
set_option autoImplicit false
set_option Elab.async false

theorem actual_upper {j : ℕ} (hl : 133 ≤ j) (hu : j ≤ 408) :
    reciprocalBin j ≤ (candidateUpper j:ℝ)/(scale:ℝ) := by
  by_cases h : j ≤ 405
  · exact FirstCellQMomentCertificates.actual_q_upper hl h
  · exact TripleRun1QTail435.actual_upper (by omega) hu

end Section4Integration.Run1QTail408

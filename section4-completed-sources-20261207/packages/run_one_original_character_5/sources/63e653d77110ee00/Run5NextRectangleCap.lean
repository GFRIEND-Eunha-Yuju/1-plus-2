import Section4Integration.Run5NextParameterBridge
import Section4Integration.Run34RectangleArithmetic

/-! One rectangle enclosure for all shifts of original paperCells 6 and 7. -/
namespace Section4Integration.Run5NextRectangleCap
open ChenSections.LowerRowProof Run34AbelBound Run2RectangleCap
open SourceCumulativeZeroEnvelope PlateauEndpointFourier
open SharpPrimePlateauEnvelope.Shells
open Run5NextParameterBridge Run1CharacterParameters Run1RampSubdivision Run1OwnedGroups
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

/-- The executable endpoints depend on j and t only; i and k occur in proof fields. -/
def actualCapBound (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80) (t : ℚ) :
    Bound (plateauCap (1/100) (logY (sourceIndex i))
      (narrowUpper (sourceIndex i) j k) (t:ℝ)) :=
  cap (box _ lowerMin lowerMax (by exact_mod_cast lower_in_rectangle i))
    (box _ (upperMin j) (upperMax j) (narrow_upper_in_rectangle i j k hk)) t

def referenceCap (j : Fin 5) (t : ℚ) := actualCapBound 0 j 0 (by decide) t

theorem same_data (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80) (t : ℚ) :
    (actualCapBound i j k hk t).lo = (referenceCap j t).lo ∧
    (actualCapBound i j k hk t).hi = (referenceCap j t).hi ∧
    (actualCapBound i j k hk t).valid = (referenceCap j t).valid := by
  exact @cap_same (logY (sourceIndex i)) (narrowUpper (sourceIndex i) j k)
    (logY (sourceIndex 0)) (narrowUpper (sourceIndex 0) j 0)
    (box _ lowerMin lowerMax (by exact_mod_cast lower_in_rectangle i))
    (box _ (upperMin j) (upperMax j) (narrow_upper_in_rectangle i j k hk))
    (box _ lowerMin lowerMax (by exact_mod_cast lower_in_rectangle 0))
    (box _ (upperMin j) (upperMax j) (narrow_upper_in_rectangle 0 j 0 (by decide)))
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ t

theorem actual_cap_enclosure (i : Fin 1) (j : Fin 5) (k : ℕ) (hk : k < 80)
    (t : ℚ) (hv : (referenceCap j t).valid = true) :
    ((referenceCap j t).lo:ℝ) ≤
      plateauCap (1/100) (logY (sourceIndex i)) (narrowUpper (sourceIndex i) j k) (t:ℝ) ∧
    plateauCap (1/100) (logY (sourceIndex i)) (narrowUpper (sourceIndex i) j k) (t:ℝ) ≤
      ((referenceCap j t).hi:ℝ) := by
  have h := same_data i j k hk t
  have hs := (actualCapBound i j k hk t).sound (h.2.2.trans hv)
  simpa only [h.1,h.2.1] using hs

end
end Section4Integration.Run5NextRectangleCap

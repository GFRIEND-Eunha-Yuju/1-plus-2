import Section4Integration.HighRange04CountData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
namespace Section4Integration.HighRange04
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
noncomputable section

def countCoreCheck (n j : ℕ) (d e : BinData) : Bool :=
  decide (d.degree ≤ e.degree ∧ (d.degree = e.degree ∨ n < (d.degree+1)*j)) &&
    (List.range (d.degree+1)).all (fun r => decide (e.coeff r = d.coeff r))

theorem countCoreCheck_sound (n j : ℕ) (d e : BinData)
    (hc : countCoreCheck n j d e = true) : CountCoreCompatible n j d e := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hd,he⟩ := of_decide_eq_true ha
  refine ⟨hd,he,?_⟩
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp hb r (List.mem_range.mpr (by omega)))
end
end Section4Integration.HighRange04

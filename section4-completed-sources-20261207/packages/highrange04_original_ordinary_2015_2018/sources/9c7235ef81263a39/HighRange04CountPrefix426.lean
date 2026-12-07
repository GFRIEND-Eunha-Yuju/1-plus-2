import Section4Integration.HighRange04CountPrefix422
import Section4Integration.HighRange04CountTail423
import Section4Integration.HighRange04CountTail424
import Section4Integration.HighRange04CountTail425
import Section4Integration.HighRange04CountTail426
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_426 : countStages cap countScale countData (table cap initialRow initialRow) 426 =
    table cap Stage426.upper Stage426.lower := by
  have h422 := prefix_422
  have h423 := Stage423.from_previous h422
  have h424 := Stage424.from_previous h423
  have h425 := Stage425.from_previous h424
  have h426 := Stage426.from_previous h425
  exact h426
end
end Section4Integration.HighRange04.Count

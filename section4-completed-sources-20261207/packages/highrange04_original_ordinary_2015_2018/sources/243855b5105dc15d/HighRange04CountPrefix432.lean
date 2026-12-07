import Section4Integration.HighRange04CountPrefix426
import Section4Integration.HighRange04CountTail427
import Section4Integration.HighRange04CountTail428
import Section4Integration.HighRange04CountTail429
import Section4Integration.HighRange04CountTail430
import Section4Integration.HighRange04CountTail431
import Section4Integration.HighRange04CountTail432
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_432 : countStages cap countScale countData (table cap initialRow initialRow) 432 =
    table cap Stage432.upper Stage432.lower := by
  have h426 := prefix_426
  have h427 := Stage427.from_previous h426
  have h428 := Stage428.from_previous h427
  have h429 := Stage429.from_previous h428
  have h430 := Stage430.from_previous h429
  have h431 := Stage431.from_previous h430
  have h432 := Stage432.from_previous h431
  exact h432
end
end Section4Integration.HighRange04.Count

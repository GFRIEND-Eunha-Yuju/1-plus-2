import Section4Integration.HighRange04CountPrefix032
import Section4Integration.HighRange04CountBand033To040
import Section4Integration.HighRange04CountBand041To048
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_48 : countStages cap countScale countData (table cap initialRow initialRow) 48 =
    table cap Stage048.upper Stage048.lower := by
  have h32 := prefix_32
  have h33 := Stage033.from_previous h32
  have h34 := Stage034.from_previous h33
  have h35 := Stage035.from_previous h34
  have h36 := Stage036.from_previous h35
  have h37 := Stage037.from_previous h36
  have h38 := Stage038.from_previous h37
  have h39 := Stage039.from_previous h38
  have h40 := Stage040.from_previous h39
  have h41 := Stage041.from_previous h40
  have h42 := Stage042.from_previous h41
  have h43 := Stage043.from_previous h42
  have h44 := Stage044.from_previous h43
  have h45 := Stage045.from_previous h44
  have h46 := Stage046.from_previous h45
  have h47 := Stage047.from_previous h46
  have h48 := Stage048.from_previous h47
  exact h48
end
end Section4Integration.HighRange04.Count

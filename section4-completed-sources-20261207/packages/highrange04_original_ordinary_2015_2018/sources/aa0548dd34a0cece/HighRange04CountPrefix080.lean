import Section4Integration.HighRange04CountPrefix064
import Section4Integration.HighRange04CountBand065To072
import Section4Integration.HighRange04CountBand073To080
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_80 : countStages cap countScale countData (table cap initialRow initialRow) 80 =
    table cap Stage080.upper Stage080.lower := by
  have h64 := prefix_64
  have h65 := Stage065.from_previous h64
  have h66 := Stage066.from_previous h65
  have h67 := Stage067.from_previous h66
  have h68 := Stage068.from_previous h67
  have h69 := Stage069.from_previous h68
  have h70 := Stage070.from_previous h69
  have h71 := Stage071.from_previous h70
  have h72 := Stage072.from_previous h71
  have h73 := Stage073.from_previous h72
  have h74 := Stage074.from_previous h73
  have h75 := Stage075.from_previous h74
  have h76 := Stage076.from_previous h75
  have h77 := Stage077.from_previous h76
  have h78 := Stage078.from_previous h77
  have h79 := Stage079.from_previous h78
  have h80 := Stage080.from_previous h79
  exact h80
end
end Section4Integration.HighRange04.Count

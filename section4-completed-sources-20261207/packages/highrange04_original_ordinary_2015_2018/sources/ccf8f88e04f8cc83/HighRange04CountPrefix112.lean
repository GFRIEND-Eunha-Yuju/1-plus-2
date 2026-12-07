import Section4Integration.HighRange04CountPrefix096
import Section4Integration.HighRange04CountBand097To104
import Section4Integration.HighRange04CountBand105To112
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_112 : countStages cap countScale countData (table cap initialRow initialRow) 112 =
    table cap Stage112.upper Stage112.lower := by
  have h96 := prefix_96
  have h97 := Stage097.from_previous h96
  have h98 := Stage098.from_previous h97
  have h99 := Stage099.from_previous h98
  have h100 := Stage100.from_previous h99
  have h101 := Stage101.from_previous h100
  have h102 := Stage102.from_previous h101
  have h103 := Stage103.from_previous h102
  have h104 := Stage104.from_previous h103
  have h105 := Stage105.from_previous h104
  have h106 := Stage106.from_previous h105
  have h107 := Stage107.from_previous h106
  have h108 := Stage108.from_previous h107
  have h109 := Stage109.from_previous h108
  have h110 := Stage110.from_previous h109
  have h111 := Stage111.from_previous h110
  have h112 := Stage112.from_previous h111
  exact h112
end
end Section4Integration.HighRange04.Count

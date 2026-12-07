import Section4Integration.HighRange04CountPrefix112
import Section4Integration.HighRange04CountBand113To120
import Section4Integration.HighRange04CountBand121To128
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_128 : countStages cap countScale countData (table cap initialRow initialRow) 128 =
    table cap Stage128.upper Stage128.lower := by
  have h112 := prefix_112
  have h113 := Stage113.from_previous h112
  have h114 := Stage114.from_previous h113
  have h115 := Stage115.from_previous h114
  have h116 := Stage116.from_previous h115
  have h117 := Stage117.from_previous h116
  have h118 := Stage118.from_previous h117
  have h119 := Stage119.from_previous h118
  have h120 := Stage120.from_previous h119
  have h121 := Stage121.from_previous h120
  have h122 := Stage122.from_previous h121
  have h123 := Stage123.from_previous h122
  have h124 := Stage124.from_previous h123
  have h125 := Stage125.from_previous h124
  have h126 := Stage126.from_previous h125
  have h127 := Stage127.from_previous h126
  have h128 := Stage128.from_previous h127
  exact h128
end
end Section4Integration.HighRange04.Count

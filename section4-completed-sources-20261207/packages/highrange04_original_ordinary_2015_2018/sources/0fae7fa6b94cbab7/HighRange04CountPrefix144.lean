import Section4Integration.HighRange04CountPrefix128
import Section4Integration.HighRange04CountBand129To136
import Section4Integration.HighRange04CountBand137To144
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_144 : countStages cap countScale countData (table cap initialRow initialRow) 144 =
    table cap Stage144.upper Stage144.lower := by
  have h128 := prefix_128
  have h129 := Stage129.from_previous h128
  have h130 := Stage130.from_previous h129
  have h131 := Stage131.from_previous h130
  have h132 := Stage132.from_previous h131
  have h133 := Stage133.from_previous h132
  have h134 := Stage134.from_previous h133
  have h135 := Stage135.from_previous h134
  have h136 := Stage136.from_previous h135
  have h137 := Stage137.from_previous h136
  have h138 := Stage138.from_previous h137
  have h139 := Stage139.from_previous h138
  have h140 := Stage140.from_previous h139
  have h141 := Stage141.from_previous h140
  have h142 := Stage142.from_previous h141
  have h143 := Stage143.from_previous h142
  have h144 := Stage144.from_previous h143
  exact h144
end
end Section4Integration.HighRange04.Count

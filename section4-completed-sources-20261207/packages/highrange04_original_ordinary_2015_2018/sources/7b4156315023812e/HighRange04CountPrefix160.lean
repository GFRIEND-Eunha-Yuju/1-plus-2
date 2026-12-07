import Section4Integration.HighRange04CountPrefix144
import Section4Integration.HighRange04CountBand145To152
import Section4Integration.HighRange04CountBand153To160
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_160 : countStages cap countScale countData (table cap initialRow initialRow) 160 =
    table cap Stage160.upper Stage160.lower := by
  have h144 := prefix_144
  have h145 := Stage145.from_previous h144
  have h146 := Stage146.from_previous h145
  have h147 := Stage147.from_previous h146
  have h148 := Stage148.from_previous h147
  have h149 := Stage149.from_previous h148
  have h150 := Stage150.from_previous h149
  have h151 := Stage151.from_previous h150
  have h152 := Stage152.from_previous h151
  have h153 := Stage153.from_previous h152
  have h154 := Stage154.from_previous h153
  have h155 := Stage155.from_previous h154
  have h156 := Stage156.from_previous h155
  have h157 := Stage157.from_previous h156
  have h158 := Stage158.from_previous h157
  have h159 := Stage159.from_previous h158
  have h160 := Stage160.from_previous h159
  exact h160
end
end Section4Integration.HighRange04.Count

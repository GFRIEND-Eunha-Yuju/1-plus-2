import Section4Integration.HighRange04CountPrefix192
import Section4Integration.HighRange04CountBand193To200
import Section4Integration.HighRange04CountBand201To208
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_208 : countStages cap countScale countData (table cap initialRow initialRow) 208 =
    table cap Stage208.upper Stage208.lower := by
  have h192 := prefix_192
  have h193 := Stage193.from_previous h192
  have h194 := Stage194.from_previous h193
  have h195 := Stage195.from_previous h194
  have h196 := Stage196.from_previous h195
  have h197 := Stage197.from_previous h196
  have h198 := Stage198.from_previous h197
  have h199 := Stage199.from_previous h198
  have h200 := Stage200.from_previous h199
  have h201 := Stage201.from_previous h200
  have h202 := Stage202.from_previous h201
  have h203 := Stage203.from_previous h202
  have h204 := Stage204.from_previous h203
  have h205 := Stage205.from_previous h204
  have h206 := Stage206.from_previous h205
  have h207 := Stage207.from_previous h206
  have h208 := Stage208.from_previous h207
  exact h208
end
end Section4Integration.HighRange04.Count

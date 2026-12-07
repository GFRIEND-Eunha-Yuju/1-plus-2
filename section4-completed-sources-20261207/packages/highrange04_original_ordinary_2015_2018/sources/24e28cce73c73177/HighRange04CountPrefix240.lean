import Section4Integration.HighRange04CountPrefix224
import Section4Integration.HighRange04CountBand225To232
import Section4Integration.HighRange04CountBand233To240
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_240 : countStages cap countScale countData (table cap initialRow initialRow) 240 =
    table cap Stage240.upper Stage240.lower := by
  have h224 := prefix_224
  have h225 := Stage225.from_previous h224
  have h226 := Stage226.from_previous h225
  have h227 := Stage227.from_previous h226
  have h228 := Stage228.from_previous h227
  have h229 := Stage229.from_previous h228
  have h230 := Stage230.from_previous h229
  have h231 := Stage231.from_previous h230
  have h232 := Stage232.from_previous h231
  have h233 := Stage233.from_previous h232
  have h234 := Stage234.from_previous h233
  have h235 := Stage235.from_previous h234
  have h236 := Stage236.from_previous h235
  have h237 := Stage237.from_previous h236
  have h238 := Stage238.from_previous h237
  have h239 := Stage239.from_previous h238
  have h240 := Stage240.from_previous h239
  exact h240
end
end Section4Integration.HighRange04.Count

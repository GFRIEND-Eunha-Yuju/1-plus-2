import Section4Integration.HighRange04CountPrefix240
import Section4Integration.HighRange04CountBand241To248
import Section4Integration.HighRange04CountBand249To256
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_256 : countStages cap countScale countData (table cap initialRow initialRow) 256 =
    table cap Stage256.upper Stage256.lower := by
  have h240 := prefix_240
  have h241 := Stage241.from_previous h240
  have h242 := Stage242.from_previous h241
  have h243 := Stage243.from_previous h242
  have h244 := Stage244.from_previous h243
  have h245 := Stage245.from_previous h244
  have h246 := Stage246.from_previous h245
  have h247 := Stage247.from_previous h246
  have h248 := Stage248.from_previous h247
  have h249 := Stage249.from_previous h248
  have h250 := Stage250.from_previous h249
  have h251 := Stage251.from_previous h250
  have h252 := Stage252.from_previous h251
  have h253 := Stage253.from_previous h252
  have h254 := Stage254.from_previous h253
  have h255 := Stage255.from_previous h254
  have h256 := Stage256.from_previous h255
  exact h256
end
end Section4Integration.HighRange04.Count

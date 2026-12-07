import Section4Integration.HighRange04CountPrefix256
import Section4Integration.HighRange04CountBand257To264
import Section4Integration.HighRange04CountBand265To272
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_272 : countStages cap countScale countData (table cap initialRow initialRow) 272 =
    table cap Stage272.upper Stage272.lower := by
  have h256 := prefix_256
  have h257 := Stage257.from_previous h256
  have h258 := Stage258.from_previous h257
  have h259 := Stage259.from_previous h258
  have h260 := Stage260.from_previous h259
  have h261 := Stage261.from_previous h260
  have h262 := Stage262.from_previous h261
  have h263 := Stage263.from_previous h262
  have h264 := Stage264.from_previous h263
  have h265 := Stage265.from_previous h264
  have h266 := Stage266.from_previous h265
  have h267 := Stage267.from_previous h266
  have h268 := Stage268.from_previous h267
  have h269 := Stage269.from_previous h268
  have h270 := Stage270.from_previous h269
  have h271 := Stage271.from_previous h270
  have h272 := Stage272.from_previous h271
  exact h272
end
end Section4Integration.HighRange04.Count

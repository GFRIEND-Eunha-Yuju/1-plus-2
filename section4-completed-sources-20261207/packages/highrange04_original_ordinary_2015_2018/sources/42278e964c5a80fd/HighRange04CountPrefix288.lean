import Section4Integration.HighRange04CountPrefix272
import Section4Integration.HighRange04CountBand273To280
import Section4Integration.HighRange04CountBand281To288
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_288 : countStages cap countScale countData (table cap initialRow initialRow) 288 =
    table cap Stage288.upper Stage288.lower := by
  have h272 := prefix_272
  have h273 := Stage273.from_previous h272
  have h274 := Stage274.from_previous h273
  have h275 := Stage275.from_previous h274
  have h276 := Stage276.from_previous h275
  have h277 := Stage277.from_previous h276
  have h278 := Stage278.from_previous h277
  have h279 := Stage279.from_previous h278
  have h280 := Stage280.from_previous h279
  have h281 := Stage281.from_previous h280
  have h282 := Stage282.from_previous h281
  have h283 := Stage283.from_previous h282
  have h284 := Stage284.from_previous h283
  have h285 := Stage285.from_previous h284
  have h286 := Stage286.from_previous h285
  have h287 := Stage287.from_previous h286
  have h288 := Stage288.from_previous h287
  exact h288
end
end Section4Integration.HighRange04.Count

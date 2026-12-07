import Section4Integration.HighRange04CountPrefix288
import Section4Integration.HighRange04CountBand289To296
import Section4Integration.HighRange04CountBand297To304
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_304 : countStages cap countScale countData (table cap initialRow initialRow) 304 =
    table cap Stage304.upper Stage304.lower := by
  have h288 := prefix_288
  have h289 := Stage289.from_previous h288
  have h290 := Stage290.from_previous h289
  have h291 := Stage291.from_previous h290
  have h292 := Stage292.from_previous h291
  have h293 := Stage293.from_previous h292
  have h294 := Stage294.from_previous h293
  have h295 := Stage295.from_previous h294
  have h296 := Stage296.from_previous h295
  have h297 := Stage297.from_previous h296
  have h298 := Stage298.from_previous h297
  have h299 := Stage299.from_previous h298
  have h300 := Stage300.from_previous h299
  have h301 := Stage301.from_previous h300
  have h302 := Stage302.from_previous h301
  have h303 := Stage303.from_previous h302
  have h304 := Stage304.from_previous h303
  exact h304
end
end Section4Integration.HighRange04.Count

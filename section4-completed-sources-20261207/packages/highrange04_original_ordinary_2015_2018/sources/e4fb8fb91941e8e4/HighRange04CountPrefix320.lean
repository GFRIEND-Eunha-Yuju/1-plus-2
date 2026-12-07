import Section4Integration.HighRange04CountPrefix304
import Section4Integration.HighRange04CountBand305To312
import Section4Integration.HighRange04CountBand313To320
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_320 : countStages cap countScale countData (table cap initialRow initialRow) 320 =
    table cap Stage320.upper Stage320.lower := by
  have h304 := prefix_304
  have h305 := Stage305.from_previous h304
  have h306 := Stage306.from_previous h305
  have h307 := Stage307.from_previous h306
  have h308 := Stage308.from_previous h307
  have h309 := Stage309.from_previous h308
  have h310 := Stage310.from_previous h309
  have h311 := Stage311.from_previous h310
  have h312 := Stage312.from_previous h311
  have h313 := Stage313.from_previous h312
  have h314 := Stage314.from_previous h313
  have h315 := Stage315.from_previous h314
  have h316 := Stage316.from_previous h315
  have h317 := Stage317.from_previous h316
  have h318 := Stage318.from_previous h317
  have h319 := Stage319.from_previous h318
  have h320 := Stage320.from_previous h319
  exact h320
end
end Section4Integration.HighRange04.Count

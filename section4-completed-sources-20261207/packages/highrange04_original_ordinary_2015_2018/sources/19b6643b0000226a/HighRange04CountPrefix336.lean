import Section4Integration.HighRange04CountPrefix320
import Section4Integration.HighRange04CountBand321To328
import Section4Integration.HighRange04CountBand329To336
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_336 : countStages cap countScale countData (table cap initialRow initialRow) 336 =
    table cap Stage336.upper Stage336.lower := by
  have h320 := prefix_320
  have h321 := Stage321.from_previous h320
  have h322 := Stage322.from_previous h321
  have h323 := Stage323.from_previous h322
  have h324 := Stage324.from_previous h323
  have h325 := Stage325.from_previous h324
  have h326 := Stage326.from_previous h325
  have h327 := Stage327.from_previous h326
  have h328 := Stage328.from_previous h327
  have h329 := Stage329.from_previous h328
  have h330 := Stage330.from_previous h329
  have h331 := Stage331.from_previous h330
  have h332 := Stage332.from_previous h331
  have h333 := Stage333.from_previous h332
  have h334 := Stage334.from_previous h333
  have h335 := Stage335.from_previous h334
  have h336 := Stage336.from_previous h335
  exact h336
end
end Section4Integration.HighRange04.Count

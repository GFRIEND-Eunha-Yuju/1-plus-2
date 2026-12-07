import Section4Integration.HighRange04CountPrefix336
import Section4Integration.HighRange04CountBand337To344
import Section4Integration.HighRange04CountBand345To352
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_352 : countStages cap countScale countData (table cap initialRow initialRow) 352 =
    table cap Stage352.upper Stage352.lower := by
  have h336 := prefix_336
  have h337 := Stage337.from_previous h336
  have h338 := Stage338.from_previous h337
  have h339 := Stage339.from_previous h338
  have h340 := Stage340.from_previous h339
  have h341 := Stage341.from_previous h340
  have h342 := Stage342.from_previous h341
  have h343 := Stage343.from_previous h342
  have h344 := Stage344.from_previous h343
  have h345 := Stage345.from_previous h344
  have h346 := Stage346.from_previous h345
  have h347 := Stage347.from_previous h346
  have h348 := Stage348.from_previous h347
  have h349 := Stage349.from_previous h348
  have h350 := Stage350.from_previous h349
  have h351 := Stage351.from_previous h350
  have h352 := Stage352.from_previous h351
  exact h352
end
end Section4Integration.HighRange04.Count

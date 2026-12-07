import Section4Integration.HighRange04CountPrefix352
import Section4Integration.HighRange04CountBand353To360
import Section4Integration.HighRange04CountBand361To368
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_368 : countStages cap countScale countData (table cap initialRow initialRow) 368 =
    table cap Stage368.upper Stage368.lower := by
  have h352 := prefix_352
  have h353 := Stage353.from_previous h352
  have h354 := Stage354.from_previous h353
  have h355 := Stage355.from_previous h354
  have h356 := Stage356.from_previous h355
  have h357 := Stage357.from_previous h356
  have h358 := Stage358.from_previous h357
  have h359 := Stage359.from_previous h358
  have h360 := Stage360.from_previous h359
  have h361 := Stage361.from_previous h360
  have h362 := Stage362.from_previous h361
  have h363 := Stage363.from_previous h362
  have h364 := Stage364.from_previous h363
  have h365 := Stage365.from_previous h364
  have h366 := Stage366.from_previous h365
  have h367 := Stage367.from_previous h366
  have h368 := Stage368.from_previous h367
  exact h368
end
end Section4Integration.HighRange04.Count

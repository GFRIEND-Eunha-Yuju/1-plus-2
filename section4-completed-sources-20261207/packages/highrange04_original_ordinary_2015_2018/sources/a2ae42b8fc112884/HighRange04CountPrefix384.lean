import Section4Integration.HighRange04CountPrefix368
import Section4Integration.HighRange04CountBand369To376
import Section4Integration.HighRange04CountBand377To384
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_384 : countStages cap countScale countData (table cap initialRow initialRow) 384 =
    table cap Stage384.upper Stage384.lower := by
  have h368 := prefix_368
  have h369 := Stage369.from_previous h368
  have h370 := Stage370.from_previous h369
  have h371 := Stage371.from_previous h370
  have h372 := Stage372.from_previous h371
  have h373 := Stage373.from_previous h372
  have h374 := Stage374.from_previous h373
  have h375 := Stage375.from_previous h374
  have h376 := Stage376.from_previous h375
  have h377 := Stage377.from_previous h376
  have h378 := Stage378.from_previous h377
  have h379 := Stage379.from_previous h378
  have h380 := Stage380.from_previous h379
  have h381 := Stage381.from_previous h380
  have h382 := Stage382.from_previous h381
  have h383 := Stage383.from_previous h382
  have h384 := Stage384.from_previous h383
  exact h384
end
end Section4Integration.HighRange04.Count

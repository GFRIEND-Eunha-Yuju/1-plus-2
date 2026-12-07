import Section4Integration.HighRange04CountPrefix384
import Section4Integration.HighRange04CountBand385To392
import Section4Integration.HighRange04CountBand393To400
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_400 : countStages cap countScale countData (table cap initialRow initialRow) 400 =
    table cap Stage400.upper Stage400.lower := by
  have h384 := prefix_384
  have h385 := Stage385.from_previous h384
  have h386 := Stage386.from_previous h385
  have h387 := Stage387.from_previous h386
  have h388 := Stage388.from_previous h387
  have h389 := Stage389.from_previous h388
  have h390 := Stage390.from_previous h389
  have h391 := Stage391.from_previous h390
  have h392 := Stage392.from_previous h391
  have h393 := Stage393.from_previous h392
  have h394 := Stage394.from_previous h393
  have h395 := Stage395.from_previous h394
  have h396 := Stage396.from_previous h395
  have h397 := Stage397.from_previous h396
  have h398 := Stage398.from_previous h397
  have h399 := Stage399.from_previous h398
  have h400 := Stage400.from_previous h399
  exact h400
end
end Section4Integration.HighRange04.Count

import Section4Integration.HighRange04CountPrefix400
import Section4Integration.HighRange04CountBand401To408
import Section4Integration.HighRange04CountBand409To416
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_416 : countStages cap countScale countData (table cap initialRow initialRow) 416 =
    table cap Stage416.upper Stage416.lower := by
  have h400 := prefix_400
  have h401 := Stage401.from_previous h400
  have h402 := Stage402.from_previous h401
  have h403 := Stage403.from_previous h402
  have h404 := Stage404.from_previous h403
  have h405 := Stage405.from_previous h404
  have h406 := Stage406.from_previous h405
  have h407 := Stage407.from_previous h406
  have h408 := Stage408.from_previous h407
  have h409 := Stage409.from_previous h408
  have h410 := Stage410.from_previous h409
  have h411 := Stage411.from_previous h410
  have h412 := Stage412.from_previous h411
  have h413 := Stage413.from_previous h412
  have h414 := Stage414.from_previous h413
  have h415 := Stage415.from_previous h414
  have h416 := Stage416.from_previous h415
  exact h416
end
end Section4Integration.HighRange04.Count

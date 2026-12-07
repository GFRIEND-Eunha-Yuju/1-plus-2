import Section4Integration.HighRange04CountPrefix432
import Section4Integration.HighRange04CountTail433
import Section4Integration.HighRange04CountTail434
import Section4Integration.HighRange04CountTail435
import Section4Integration.HighRange04CountTail436
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_436 : countStages cap countScale countData (table cap initialRow initialRow) 436 =
    table cap Stage436.upper Stage436.lower := by
  have h432 := prefix_432
  have h433 := Stage433.from_previous h432
  have h434 := Stage434.from_previous h433
  have h435 := Stage435.from_previous h434
  have h436 := Stage436.from_previous h435
  exact h436
end
end Section4Integration.HighRange04.Count

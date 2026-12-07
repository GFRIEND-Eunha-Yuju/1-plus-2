import Section4Integration.HighRange04CountPrefix416
import Section4Integration.HighRange04CountTail417
import Section4Integration.HighRange04CountTail418
import Section4Integration.HighRange04CountTail419
import Section4Integration.HighRange04CountTail420
import Section4Integration.HighRange04CountTail421
import Section4Integration.HighRange04CountTail422
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_422 : countStages cap countScale countData (table cap initialRow initialRow) 422 =
    table cap Stage422.upper Stage422.lower := by
  have h416 := prefix_416
  have h417 := Stage417.from_previous h416
  have h418 := Stage418.from_previous h417
  have h419 := Stage419.from_previous h418
  have h420 := Stage420.from_previous h419
  have h421 := Stage421.from_previous h420
  have h422 := Stage422.from_previous h421
  exact h422
end
end Section4Integration.HighRange04.Count

import Section4Integration.HighRange04CountPrefix016
import Section4Integration.HighRange04CountBand017To024
import Section4Integration.HighRange04CountBand025To032
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_32 : countStages cap countScale countData (table cap initialRow initialRow) 32 =
    table cap Stage032.upper Stage032.lower := by
  have h16 := prefix_16
  have h17 := Stage017.from_previous h16
  have h18 := Stage018.from_previous h17
  have h19 := Stage019.from_previous h18
  have h20 := Stage020.from_previous h19
  have h21 := Stage021.from_previous h20
  have h22 := Stage022.from_previous h21
  have h23 := Stage023.from_previous h22
  have h24 := Stage024.from_previous h23
  have h25 := Stage025.from_previous h24
  have h26 := Stage026.from_previous h25
  have h27 := Stage027.from_previous h26
  have h28 := Stage028.from_previous h27
  have h29 := Stage029.from_previous h28
  have h30 := Stage030.from_previous h29
  have h31 := Stage031.from_previous h30
  have h32 := Stage032.from_previous h31
  exact h32
end
end Section4Integration.HighRange04.Count

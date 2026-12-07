import Section4Integration.HighRange04CountInputs
import Section4Integration.HighRange04CountBand001To008
import Section4Integration.HighRange04CountBand009To016
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_16 : countStages cap countScale countData (table cap initialRow initialRow) 16 =
    table cap Stage016.upper Stage016.lower := by
  have h0 : countStages cap countScale countData (table cap initialRow initialRow) 0 = table cap initialRow initialRow := rfl
  have h1 := Stage001.from_previous h0
  have h2 := Stage002.from_previous h1
  have h3 := Stage003.from_previous h2
  have h4 := Stage004.from_previous h3
  have h5 := Stage005.from_previous h4
  have h6 := Stage006.from_previous h5
  have h7 := Stage007.from_previous h6
  have h8 := Stage008.from_previous h7
  have h9 := Stage009.from_previous h8
  have h10 := Stage010.from_previous h9
  have h11 := Stage011.from_previous h10
  have h12 := Stage012.from_previous h11
  have h13 := Stage013.from_previous h12
  have h14 := Stage014.from_previous h13
  have h15 := Stage015.from_previous h14
  have h16 := Stage016.from_previous h15
  exact h16
end
end Section4Integration.HighRange04.Count

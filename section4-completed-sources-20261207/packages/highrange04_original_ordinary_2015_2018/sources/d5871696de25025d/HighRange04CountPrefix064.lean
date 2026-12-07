import Section4Integration.HighRange04CountPrefix048
import Section4Integration.HighRange04CountBand049To056
import Section4Integration.HighRange04CountBand057To064
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_64 : countStages cap countScale countData (table cap initialRow initialRow) 64 =
    table cap Stage064.upper Stage064.lower := by
  have h48 := prefix_48
  have h49 := Stage049.from_previous h48
  have h50 := Stage050.from_previous h49
  have h51 := Stage051.from_previous h50
  have h52 := Stage052.from_previous h51
  have h53 := Stage053.from_previous h52
  have h54 := Stage054.from_previous h53
  have h55 := Stage055.from_previous h54
  have h56 := Stage056.from_previous h55
  have h57 := Stage057.from_previous h56
  have h58 := Stage058.from_previous h57
  have h59 := Stage059.from_previous h58
  have h60 := Stage060.from_previous h59
  have h61 := Stage061.from_previous h60
  have h62 := Stage062.from_previous h61
  have h63 := Stage063.from_previous h62
  have h64 := Stage064.from_previous h63
  exact h64
end
end Section4Integration.HighRange04.Count

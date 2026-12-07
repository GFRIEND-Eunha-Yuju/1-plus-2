import Section4Integration.HighRange04CountPrefix080
import Section4Integration.HighRange04CountBand081To088
import Section4Integration.HighRange04CountBand089To096
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_96 : countStages cap countScale countData (table cap initialRow initialRow) 96 =
    table cap Stage096.upper Stage096.lower := by
  have h80 := prefix_80
  have h81 := Stage081.from_previous h80
  have h82 := Stage082.from_previous h81
  have h83 := Stage083.from_previous h82
  have h84 := Stage084.from_previous h83
  have h85 := Stage085.from_previous h84
  have h86 := Stage086.from_previous h85
  have h87 := Stage087.from_previous h86
  have h88 := Stage088.from_previous h87
  have h89 := Stage089.from_previous h88
  have h90 := Stage090.from_previous h89
  have h91 := Stage091.from_previous h90
  have h92 := Stage092.from_previous h91
  have h93 := Stage093.from_previous h92
  have h94 := Stage094.from_previous h93
  have h95 := Stage095.from_previous h94
  have h96 := Stage096.from_previous h95
  exact h96
end
end Section4Integration.HighRange04.Count

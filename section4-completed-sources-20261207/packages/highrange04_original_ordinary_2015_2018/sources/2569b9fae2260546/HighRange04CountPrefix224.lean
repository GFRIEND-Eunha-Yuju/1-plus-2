import Section4Integration.HighRange04CountPrefix208
import Section4Integration.HighRange04CountBand209To216
import Section4Integration.HighRange04CountBand217To224
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_224 : countStages cap countScale countData (table cap initialRow initialRow) 224 =
    table cap Stage224.upper Stage224.lower := by
  have h208 := prefix_208
  have h209 := Stage209.from_previous h208
  have h210 := Stage210.from_previous h209
  have h211 := Stage211.from_previous h210
  have h212 := Stage212.from_previous h211
  have h213 := Stage213.from_previous h212
  have h214 := Stage214.from_previous h213
  have h215 := Stage215.from_previous h214
  have h216 := Stage216.from_previous h215
  have h217 := Stage217.from_previous h216
  have h218 := Stage218.from_previous h217
  have h219 := Stage219.from_previous h218
  have h220 := Stage220.from_previous h219
  have h221 := Stage221.from_previous h220
  have h222 := Stage222.from_previous h221
  have h223 := Stage223.from_previous h222
  have h224 := Stage224.from_previous h223
  exact h224
end
end Section4Integration.HighRange04.Count

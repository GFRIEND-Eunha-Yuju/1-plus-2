import Section4Integration.HighRange04CountPrefix176
import Section4Integration.HighRange04CountBand177To184
import Section4Integration.HighRange04CountBand185To192
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_192 : countStages cap countScale countData (table cap initialRow initialRow) 192 =
    table cap Stage192.upper Stage192.lower := by
  have h176 := prefix_176
  have h177 := Stage177.from_previous h176
  have h178 := Stage178.from_previous h177
  have h179 := Stage179.from_previous h178
  have h180 := Stage180.from_previous h179
  have h181 := Stage181.from_previous h180
  have h182 := Stage182.from_previous h181
  have h183 := Stage183.from_previous h182
  have h184 := Stage184.from_previous h183
  have h185 := Stage185.from_previous h184
  have h186 := Stage186.from_previous h185
  have h187 := Stage187.from_previous h186
  have h188 := Stage188.from_previous h187
  have h189 := Stage189.from_previous h188
  have h190 := Stage190.from_previous h189
  have h191 := Stage191.from_previous h190
  have h192 := Stage192.from_previous h191
  exact h192
end
end Section4Integration.HighRange04.Count

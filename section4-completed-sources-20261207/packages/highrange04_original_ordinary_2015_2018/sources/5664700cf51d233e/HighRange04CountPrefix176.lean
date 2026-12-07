import Section4Integration.HighRange04CountPrefix160
import Section4Integration.HighRange04CountBand161To168
import Section4Integration.HighRange04CountBand169To176
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem prefix_176 : countStages cap countScale countData (table cap initialRow initialRow) 176 =
    table cap Stage176.upper Stage176.lower := by
  have h160 := prefix_160
  have h161 := Stage161.from_previous h160
  have h162 := Stage162.from_previous h161
  have h163 := Stage163.from_previous h162
  have h164 := Stage164.from_previous h163
  have h165 := Stage165.from_previous h164
  have h166 := Stage166.from_previous h165
  have h167 := Stage167.from_previous h166
  have h168 := Stage168.from_previous h167
  have h169 := Stage169.from_previous h168
  have h170 := Stage170.from_previous h169
  have h171 := Stage171.from_previous h170
  have h172 := Stage172.from_previous h171
  have h173 := Stage173.from_previous h172
  have h174 := Stage174.from_previous h173
  have h175 := Stage175.from_previous h174
  have h176 := Stage176.from_previous h175
  exact h176
end
end Section4Integration.HighRange04.Count

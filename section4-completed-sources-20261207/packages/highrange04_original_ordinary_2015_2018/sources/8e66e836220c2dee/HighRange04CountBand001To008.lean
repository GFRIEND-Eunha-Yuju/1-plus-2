import Section4Integration.HighRange04CountChecks
import Section4Integration.CountRecovery416Step001
import Section4Integration.CountRecovery416Step002
import Section4Integration.CountRecovery416Step003
import Section4Integration.CountRecovery416Step004
import Section4Integration.CountRecovery416Step005
import Section4Integration.CountRecovery416Step006
import Section4Integration.CountRecovery416Step007
import Section4Integration.CountRecovery416Step008
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
namespace Section4Integration.HighRange04.Count
open Section4.RosserMultiBin
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
open Section4Integration.LinearProductionCountFast
noncomputable section
namespace Stage001
def previous_upper_tail : Row := (.leaf 1)
def previous_upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage001.previous_upper previous_upper_tail
def previous_lower_tail : Row := (.leaf 1)
def previous_lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage001.previous_lower previous_lower_tail
def upper_tail : Row := (.leaf 1)
def upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage001.upper upper_tail
def lower_tail : Row := (.leaf 1)
def lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage001.lower lower_tail
theorem compatible : CountCoreCompatible 2173 1 (Section4Integration.LinearProductionCount.countData 1) (countData 1) :=
  countCoreCheck_sound _ _ _ _ (by decide +kernel)
theorem checked_true : countBandCheck 2173 cap countScale 1 (countData 1) previous_upper previous_lower upper lower true = true := by decide +kernel
theorem checked_false : countBandCheck 2173 cap countScale 1 (countData 1) previous_upper previous_lower upper lower false = true := by decide +kernel
theorem step : countStep cap countScale 1 (countData 1) (table cap previous_upper previous_lower) = table cap upper lower :=
  count_splice_sound 2173 cap 1 (by decide) countScale _ _ compatible
    Section4Integration.CountRecovery416.Stage001.previous_upper Section4Integration.CountRecovery416.Stage001.previous_lower Section4Integration.CountRecovery416.Stage001.upper Section4Integration.CountRecovery416.Stage001.lower
    previous_upper_tail previous_lower_tail upper_tail lower_tail Section4Integration.CountRecovery416.Stage001.step checked_true checked_false
theorem from_previous
    (hp : countStages cap countScale countData (table cap initialRow initialRow) 0 = table cap previous_upper previous_lower) :
    countStages cap countScale countData (table cap initialRow initialRow) 1 = table cap upper lower :=
  count_stage_checked cap countScale countData (table cap initialRow initialRow) 0 previous_upper previous_lower upper lower hp step
end Stage001
namespace Stage002
def previous_upper_tail : Row := (.leaf 1)
def previous_upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage002.previous_upper previous_upper_tail
def previous_lower_tail : Row := (.leaf 1)
def previous_lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage002.previous_lower previous_lower_tail
def upper_tail : Row := (.leaf 4)
def upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage002.upper upper_tail
def lower_tail : Row := (.leaf 4)
def lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage002.lower lower_tail
theorem compatible : CountCoreCompatible 2173 2 (Section4Integration.LinearProductionCount.countData 2) (countData 2) :=
  countCoreCheck_sound _ _ _ _ (by decide +kernel)
theorem checked_true : countBandCheck 2173 cap countScale 2 (countData 2) previous_upper previous_lower upper lower true = true := by decide +kernel
theorem checked_false : countBandCheck 2173 cap countScale 2 (countData 2) previous_upper previous_lower upper lower false = true := by decide +kernel
theorem step : countStep cap countScale 2 (countData 2) (table cap previous_upper previous_lower) = table cap upper lower :=
  count_splice_sound 2173 cap 2 (by decide) countScale _ _ compatible
    Section4Integration.CountRecovery416.Stage002.previous_upper Section4Integration.CountRecovery416.Stage002.previous_lower Section4Integration.CountRecovery416.Stage002.upper Section4Integration.CountRecovery416.Stage002.lower
    previous_upper_tail previous_lower_tail upper_tail lower_tail Section4Integration.CountRecovery416.Stage002.step checked_true checked_false
theorem from_previous
    (hp : countStages cap countScale countData (table cap initialRow initialRow) 1 = table cap previous_upper previous_lower) :
    countStages cap countScale countData (table cap initialRow initialRow) 2 = table cap upper lower :=
  count_stage_checked cap countScale countData (table cap initialRow initialRow) 1 previous_upper previous_lower upper lower hp step
end Stage002
namespace Stage003
def previous_upper_tail : Row := (.leaf 4)
def previous_upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage003.previous_upper previous_upper_tail
def previous_lower_tail : Row := (.leaf 4)
def previous_lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage003.previous_lower previous_lower_tail
def upper_tail : Row := (.leaf 8)
def upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage003.upper upper_tail
def lower_tail : Row := (.leaf 8)
def lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage003.lower lower_tail
theorem compatible : CountCoreCompatible 2173 3 (Section4Integration.LinearProductionCount.countData 3) (countData 3) :=
  countCoreCheck_sound _ _ _ _ (by decide +kernel)
theorem checked_true : countBandCheck 2173 cap countScale 3 (countData 3) previous_upper previous_lower upper lower true = true := by decide +kernel
theorem checked_false : countBandCheck 2173 cap countScale 3 (countData 3) previous_upper previous_lower upper lower false = true := by decide +kernel
theorem step : countStep cap countScale 3 (countData 3) (table cap previous_upper previous_lower) = table cap upper lower :=
  count_splice_sound 2173 cap 3 (by decide) countScale _ _ compatible
    Section4Integration.CountRecovery416.Stage003.previous_upper Section4Integration.CountRecovery416.Stage003.previous_lower Section4Integration.CountRecovery416.Stage003.upper Section4Integration.CountRecovery416.Stage003.lower
    previous_upper_tail previous_lower_tail upper_tail lower_tail Section4Integration.CountRecovery416.Stage003.step checked_true checked_false
theorem from_previous
    (hp : countStages cap countScale countData (table cap initialRow initialRow) 2 = table cap previous_upper previous_lower) :
    countStages cap countScale countData (table cap initialRow initialRow) 3 = table cap upper lower :=
  count_stage_checked cap countScale countData (table cap initialRow initialRow) 2 previous_upper previous_lower upper lower hp step
end Stage003
namespace Stage004
def previous_upper_tail : Row := (.leaf 8)
def previous_upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage004.previous_upper previous_upper_tail
def previous_lower_tail : Row := (.leaf 8)
def previous_lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage004.previous_lower previous_lower_tail
def upper_tail : Row := (.leaf 17)
def upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage004.upper upper_tail
def lower_tail : Row := (.leaf 17)
def lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage004.lower lower_tail
theorem compatible : CountCoreCompatible 2173 4 (Section4Integration.LinearProductionCount.countData 4) (countData 4) :=
  countCoreCheck_sound _ _ _ _ (by decide +kernel)
theorem checked_true : countBandCheck 2173 cap countScale 4 (countData 4) previous_upper previous_lower upper lower true = true := by decide +kernel
theorem checked_false : countBandCheck 2173 cap countScale 4 (countData 4) previous_upper previous_lower upper lower false = true := by decide +kernel
theorem step : countStep cap countScale 4 (countData 4) (table cap previous_upper previous_lower) = table cap upper lower :=
  count_splice_sound 2173 cap 4 (by decide) countScale _ _ compatible
    Section4Integration.CountRecovery416.Stage004.previous_upper Section4Integration.CountRecovery416.Stage004.previous_lower Section4Integration.CountRecovery416.Stage004.upper Section4Integration.CountRecovery416.Stage004.lower
    previous_upper_tail previous_lower_tail upper_tail lower_tail Section4Integration.CountRecovery416.Stage004.step checked_true checked_false
theorem from_previous
    (hp : countStages cap countScale countData (table cap initialRow initialRow) 3 = table cap previous_upper previous_lower) :
    countStages cap countScale countData (table cap initialRow initialRow) 4 = table cap upper lower :=
  count_stage_checked cap countScale countData (table cap initialRow initialRow) 3 previous_upper previous_lower upper lower hp step
end Stage004
namespace Stage005
def previous_upper_tail : Row := (.leaf 17)
def previous_upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage005.previous_upper previous_upper_tail
def previous_lower_tail : Row := (.leaf 17)
def previous_lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage005.previous_lower previous_lower_tail
def upper_tail : Row := (.leaf 37)
def upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage005.upper upper_tail
def lower_tail : Row := (.leaf 37)
def lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage005.lower lower_tail
theorem compatible : CountCoreCompatible 2173 5 (Section4Integration.LinearProductionCount.countData 5) (countData 5) :=
  countCoreCheck_sound _ _ _ _ (by decide +kernel)
theorem checked_true : countBandCheck 2173 cap countScale 5 (countData 5) previous_upper previous_lower upper lower true = true := by decide +kernel
theorem checked_false : countBandCheck 2173 cap countScale 5 (countData 5) previous_upper previous_lower upper lower false = true := by decide +kernel
theorem step : countStep cap countScale 5 (countData 5) (table cap previous_upper previous_lower) = table cap upper lower :=
  count_splice_sound 2173 cap 5 (by decide) countScale _ _ compatible
    Section4Integration.CountRecovery416.Stage005.previous_upper Section4Integration.CountRecovery416.Stage005.previous_lower Section4Integration.CountRecovery416.Stage005.upper Section4Integration.CountRecovery416.Stage005.lower
    previous_upper_tail previous_lower_tail upper_tail lower_tail Section4Integration.CountRecovery416.Stage005.step checked_true checked_false
theorem from_previous
    (hp : countStages cap countScale countData (table cap initialRow initialRow) 4 = table cap previous_upper previous_lower) :
    countStages cap countScale countData (table cap initialRow initialRow) 5 = table cap upper lower :=
  count_stage_checked cap countScale countData (table cap initialRow initialRow) 4 previous_upper previous_lower upper lower hp step
end Stage005
namespace Stage006
def previous_upper_tail : Row := (.leaf 37)
def previous_upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage006.previous_upper previous_upper_tail
def previous_lower_tail : Row := (.leaf 37)
def previous_lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage006.previous_lower previous_lower_tail
def upper_tail : Row := (.leaf 86)
def upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage006.upper upper_tail
def lower_tail : Row := (.leaf 86)
def lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage006.lower lower_tail
theorem compatible : CountCoreCompatible 2173 6 (Section4Integration.LinearProductionCount.countData 6) (countData 6) :=
  countCoreCheck_sound _ _ _ _ (by decide +kernel)
theorem checked_true : countBandCheck 2173 cap countScale 6 (countData 6) previous_upper previous_lower upper lower true = true := by decide +kernel
theorem checked_false : countBandCheck 2173 cap countScale 6 (countData 6) previous_upper previous_lower upper lower false = true := by decide +kernel
theorem step : countStep cap countScale 6 (countData 6) (table cap previous_upper previous_lower) = table cap upper lower :=
  count_splice_sound 2173 cap 6 (by decide) countScale _ _ compatible
    Section4Integration.CountRecovery416.Stage006.previous_upper Section4Integration.CountRecovery416.Stage006.previous_lower Section4Integration.CountRecovery416.Stage006.upper Section4Integration.CountRecovery416.Stage006.lower
    previous_upper_tail previous_lower_tail upper_tail lower_tail Section4Integration.CountRecovery416.Stage006.step checked_true checked_false
theorem from_previous
    (hp : countStages cap countScale countData (table cap initialRow initialRow) 5 = table cap previous_upper previous_lower) :
    countStages cap countScale countData (table cap initialRow initialRow) 6 = table cap upper lower :=
  count_stage_checked cap countScale countData (table cap initialRow initialRow) 5 previous_upper previous_lower upper lower hp step
end Stage006
namespace Stage007
def previous_upper_tail : Row := (.leaf 86)
def previous_upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage007.previous_upper previous_upper_tail
def previous_lower_tail : Row := (.leaf 86)
def previous_lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage007.previous_lower previous_lower_tail
def upper_tail : Row := (.leaf 198)
def upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage007.upper upper_tail
def lower_tail : Row := (.leaf 198)
def lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage007.lower lower_tail
theorem compatible : CountCoreCompatible 2173 7 (Section4Integration.LinearProductionCount.countData 7) (countData 7) :=
  countCoreCheck_sound _ _ _ _ (by decide +kernel)
theorem checked_true : countBandCheck 2173 cap countScale 7 (countData 7) previous_upper previous_lower upper lower true = true := by decide +kernel
theorem checked_false : countBandCheck 2173 cap countScale 7 (countData 7) previous_upper previous_lower upper lower false = true := by decide +kernel
theorem step : countStep cap countScale 7 (countData 7) (table cap previous_upper previous_lower) = table cap upper lower :=
  count_splice_sound 2173 cap 7 (by decide) countScale _ _ compatible
    Section4Integration.CountRecovery416.Stage007.previous_upper Section4Integration.CountRecovery416.Stage007.previous_lower Section4Integration.CountRecovery416.Stage007.upper Section4Integration.CountRecovery416.Stage007.lower
    previous_upper_tail previous_lower_tail upper_tail lower_tail Section4Integration.CountRecovery416.Stage007.step checked_true checked_false
theorem from_previous
    (hp : countStages cap countScale countData (table cap initialRow initialRow) 6 = table cap previous_upper previous_lower) :
    countStages cap countScale countData (table cap initialRow initialRow) 7 = table cap upper lower :=
  count_stage_checked cap countScale countData (table cap initialRow initialRow) 6 previous_upper previous_lower upper lower hp step
end Stage007
namespace Stage008
def previous_upper_tail : Row := (.leaf 198)
def previous_upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage008.previous_upper previous_upper_tail
def previous_lower_tail : Row := (.leaf 198)
def previous_lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage008.previous_lower previous_lower_tail
def upper_tail : Row := (.leaf 460)
def upper : Row := splice 2173 Section4Integration.CountRecovery416.Stage008.upper upper_tail
def lower_tail : Row := (.leaf 460)
def lower : Row := splice 2173 Section4Integration.CountRecovery416.Stage008.lower lower_tail
theorem compatible : CountCoreCompatible 2173 8 (Section4Integration.LinearProductionCount.countData 8) (countData 8) :=
  countCoreCheck_sound _ _ _ _ (by decide +kernel)
theorem checked_true : countBandCheck 2173 cap countScale 8 (countData 8) previous_upper previous_lower upper lower true = true := by decide +kernel
theorem checked_false : countBandCheck 2173 cap countScale 8 (countData 8) previous_upper previous_lower upper lower false = true := by decide +kernel
theorem step : countStep cap countScale 8 (countData 8) (table cap previous_upper previous_lower) = table cap upper lower :=
  count_splice_sound 2173 cap 8 (by decide) countScale _ _ compatible
    Section4Integration.CountRecovery416.Stage008.previous_upper Section4Integration.CountRecovery416.Stage008.previous_lower Section4Integration.CountRecovery416.Stage008.upper Section4Integration.CountRecovery416.Stage008.lower
    previous_upper_tail previous_lower_tail upper_tail lower_tail Section4Integration.CountRecovery416.Stage008.step checked_true checked_false
theorem from_previous
    (hp : countStages cap countScale countData (table cap initialRow initialRow) 7 = table cap previous_upper previous_lower) :
    countStages cap countScale countData (table cap initialRow initialRow) 8 = table cap upper lower :=
  count_stage_checked cap countScale countData (table cap initialRow initialRow) 7 previous_upper previous_lower upper lower hp step
end Stage008
end
end Section4Integration.HighRange04.Count

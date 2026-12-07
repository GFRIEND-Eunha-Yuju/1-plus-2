import Section4.RunTwoLateWindow27
import Section4Integration.RunTwoLateRows49
import Section4.RunOneLateReweight
import Section4.RunTwoLateEndpoints266276
import Section4.RunOneMoments208To215
import Section4.RunOneMoments216To223
import Section4.RunOneMoments224To231
import Section4.RunOneMoments232To239
import Section4.RunOneMoments240To247
import Section4.RunOneMoments248To249
import Section4.RunOneMoments250To251
import Section4.RunOneMoments252To254
import Section4.RunTwoMoments255
import Section4.RunTwoMoments256258
import Section4.RunTwoMoments259
import Section4.RunTwoMoments260261
import Section4.RunTwoMoments262
import Section4.RunTwoMoments263265
import Section4.RunTwoMoments266
import Section4.RunTwoMoments267
import Section4.RunTwoMoments268
import Section4.RunTwoMoments269
import Section4.RunTwoMoments270
import Section4.RunTwoMoments271
import Section4.RunTwoMoments272
import Section4.RunTwoMoments273
import Section4.RunTwoMoments274
import Section4.RunTwoMoments275
import Section4.RunTwoMoments276
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace Section4.RunTwoLateMoment27
open scoped BigOperators Classical
open Section4.RunOnePrunedSource
open Section4.PrunedFirstCellSource (firstZ)
open Section4.PrunedFirstCellCertificate
open Section4.PrunedConductorRounding (sourceScale)
open Section4.RunOneMiddlePartition
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryAPBridge
noncomputable section
private def row25 : ChenSections.LowerRowProof.Row := ⟨33/8,18,2,10,1,false,0⟩
private def fee25 : ChenSections.LowerRowProof.FeeBounds := ⟨(6015111011/5000000000 : ℚ),(8800739/100000000000000 : ℚ),(1616663/100000000000000 : ℚ)⟩
private theorem row_valid25 : Section4Integration.SecondCellSeventeenRows.validBlocks row25 = true := by decide +kernel
private theorem row_density25 : ChenSections.LowerRowProof.blockDensity (Section4Integration.SecondCellSeventeenRows.tailBlock row25.k row25.m) < 1 := by decide +kernel
private theorem fee_checked25 : Section4Integration.RunOneEarlyDirectedBounds.feesCheck (191/4) 23376565894 row25 fee25 = true := by decide +kernel
private theorem fee_valid25 : Section4Integration.RunOneEarlyVerifier.FeesValid (191/4) row25 fee25 :=
  Section4Integration.RunOneEarlyDirectedBounds.fees_sound fee_checked25

def selected208 : Fin 532 := 3
def coeffA208 : ℚ := (6015111011/5000000000 : ℚ)
def coeffB208 : ℚ := (2036763467938646179644837311/6830797912456550240450000000000000 : ℚ)
def bound208 : ℚ := (4413475934258003257695330073350403939007/683079791245655024045000000000000000000000 : ℚ)
theorem bin_208 (N top : ℕ) (ht : 208 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 208, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound208:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid25 row_valid25 row_density25
    (by norm_num) (by norm_num at he ⊢; exact he) N top 208 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee25).A = coeffA208 := by rfl
  have hb : (fee25).C + (fee25).D*(208/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB208 := by
    norm_num [fee25,coeffB208]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 208, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA208:ℝ)*(∑ q ∈ primeBin top 208, 1/(q.totient:ℝ)) + (primeBin top 208).card*(coeffB208:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 208) (PrunedLateEndpoints.endpoint 207+1) (PrunedLateEndpoints.endpoint 208+1)
    coeffA208 coeffB208 (by norm_num [coeffA208]) (by norm_num [coeffB208])
    (fun q hq => RunOneLateReweight.old_bin_range top 208 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord208.blocks PrunedLateWord208.adjacent_checked PrunedLateWord208.blocks_checked
    RunOneMoments208To215.reciprocal208 RunOneMoments208To215.count208 RunOneMoments208To215.reciprocal208_checked RunOneMoments208To215.count208_checked
  have hb : (coeffA208:ℝ)*((RunOneMoments208To215.reciprocal208:ℝ)/10^12) +
      (RunOneMoments208To215.count208:ℝ)*(coeffB208:ℝ) = (bound208:ℝ) := by
    norm_num [coeffA208, coeffB208, bound208, RunOneMoments208To215.reciprocal208, RunOneMoments208To215.count208]
  exact (hs.trans hf).trans_eq hb

private def row24 : ChenSections.LowerRowProof.Row := ⟨33/8,18,2,9,1,false,0⟩
private def fee24 : ChenSections.LowerRowProof.FeeBounds := ⟨(6176783357/5000000000 : ℚ),(100807/1562500000000 : ℚ),(1247979/100000000000000 : ℚ)⟩
private theorem row_valid24 : Section4Integration.SecondCellSeventeenRows.validBlocks row24 = true := by decide +kernel
private theorem row_density24 : ChenSections.LowerRowProof.blockDensity (Section4Integration.SecondCellSeventeenRows.tailBlock row24.k row24.m) < 1 := by decide +kernel
private theorem fee_checked24 : Section4Integration.RunOneEarlyDirectedBounds.feesCheck (191/4) 23376565894 row24 fee24 = true := by decide +kernel
private theorem fee_valid24 : Section4Integration.RunOneEarlyVerifier.FeesValid (191/4) row24 fee24 :=
  Section4Integration.RunOneEarlyDirectedBounds.fees_sound fee_checked24

def selected209 : Fin 532 := 3
def coeffA209 : ℚ := (6176783357/5000000000 : ℚ)
def coeffB209 : ℚ := (49735583199492415592984585011/218585533198609607694400000000000000 : ℚ)
def bound209 : ℚ := (4361989534442809418482741702489750691333/683079791245655024045000000000000000000000 : ℚ)
theorem bin_209 (N top : ℕ) (ht : 209 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 209, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound209:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid24 row_valid24 row_density24
    (by norm_num) (by norm_num at he ⊢; exact he) N top 209 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee24).A = coeffA209 := by rfl
  have hb : (fee24).C + (fee24).D*(209/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB209 := by
    norm_num [fee24,coeffB209]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 209, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA209:ℝ)*(∑ q ∈ primeBin top 209, 1/(q.totient:ℝ)) + (primeBin top 209).card*(coeffB209:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 209) (PrunedLateEndpoints.endpoint 208+1) (PrunedLateEndpoints.endpoint 209+1)
    coeffA209 coeffB209 (by norm_num [coeffA209]) (by norm_num [coeffB209])
    (fun q hq => RunOneLateReweight.old_bin_range top 209 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord209.blocks PrunedLateWord209.adjacent_checked PrunedLateWord209.blocks_checked
    RunOneMoments208To215.reciprocal209 RunOneMoments208To215.count209 RunOneMoments208To215.reciprocal209_checked RunOneMoments208To215.count209_checked
  have hb : (coeffA209:ℝ)*((RunOneMoments208To215.reciprocal209:ℝ)/10^12) +
      (RunOneMoments208To215.count209:ℝ)*(coeffB209:ℝ) = (bound209:ℝ) := by
    norm_num [coeffA209, coeffB209, bound209, RunOneMoments208To215.reciprocal209, RunOneMoments208To215.count209]
  exact (hs.trans hf).trans_eq hb

def selected210 : Fin 532 := 3
def coeffA210 : ℚ := (6176783357/5000000000 : ℚ)
def coeffB210 : ℚ := (24953038523226103927617558011/109292766599304803847200000000000000 : ℚ)
def bound210 : ℚ := (2215734932047415388460853607924150994673/341539895622827512022500000000000000000000 : ℚ)
theorem bin_210 (N top : ℕ) (ht : 210 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 210, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound210:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid24 row_valid24 row_density24
    (by norm_num) (by norm_num at he ⊢; exact he) N top 210 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee24).A = coeffA210 := by rfl
  have hb : (fee24).C + (fee24).D*(210/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB210 := by
    norm_num [fee24,coeffB210]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 210, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA210:ℝ)*(∑ q ∈ primeBin top 210, 1/(q.totient:ℝ)) + (primeBin top 210).card*(coeffB210:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 210) (PrunedLateEndpoints.endpoint 209+1) (PrunedLateEndpoints.endpoint 210+1)
    coeffA210 coeffB210 (by norm_num [coeffA210]) (by norm_num [coeffB210])
    (fun q hq => RunOneLateReweight.old_bin_range top 210 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord210.blocks PrunedLateWord210.adjacent_checked PrunedLateWord210.blocks_checked
    RunOneMoments208To215.reciprocal210 RunOneMoments208To215.count210 RunOneMoments208To215.reciprocal210_checked RunOneMoments208To215.count210_checked
  have hb : (coeffA210:ℝ)*((RunOneMoments208To215.reciprocal210:ℝ)/10^12) +
      (RunOneMoments208To215.count210:ℝ)*(coeffB210:ℝ) = (bound210:ℝ) := by
    norm_num [coeffA210, coeffB210, bound210, RunOneMoments208To215.reciprocal210, RunOneMoments208To215.count210]
  exact (hs.trans hf).trans_eq hb

def selected211 : Fin 532 := 3
def coeffA211 : ℚ := (6176783357/5000000000 : ℚ)
def coeffB211 : ℚ := (50076570893412000117485647033/218585533198609607694400000000000000 : ℚ)
def bound211 : ℚ := (438097592489010324712339544564662269347/68307979124565502404500000000000000000000 : ℚ)
theorem bin_211 (N top : ℕ) (ht : 211 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 211, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound211:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid24 row_valid24 row_density24
    (by norm_num) (by norm_num at he ⊢; exact he) N top 211 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee24).A = coeffA211 := by rfl
  have hb : (fee24).C + (fee24).D*(211/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB211 := by
    norm_num [fee24,coeffB211]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 211, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA211:ℝ)*(∑ q ∈ primeBin top 211, 1/(q.totient:ℝ)) + (primeBin top 211).card*(coeffB211:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 211) (PrunedLateEndpoints.endpoint 210+1) (PrunedLateEndpoints.endpoint 211+1)
    coeffA211 coeffB211 (by norm_num [coeffA211]) (by norm_num [coeffB211])
    (fun q hq => RunOneLateReweight.old_bin_range top 211 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord211.blocks PrunedLateWord211.adjacent_checked PrunedLateWord211.blocks_checked
    RunOneMoments208To215.reciprocal211 RunOneMoments208To215.count211 RunOneMoments208To215.reciprocal211_checked RunOneMoments208To215.count211_checked
  have hb : (coeffA211:ℝ)*((RunOneMoments208To215.reciprocal211:ℝ)/10^12) +
      (RunOneMoments208To215.count211:ℝ)*(coeffB211:ℝ) = (bound211:ℝ) := by
    norm_num [coeffA211, coeffB211, bound211, RunOneMoments208To215.reciprocal211, RunOneMoments208To215.count211]
  exact (hs.trans hf).trans_eq hb

def selected212 : Fin 532 := 3
def coeffA212 : ℚ := (6176783357/5000000000 : ℚ)
def coeffB212 : ℚ := (12561766185092948094934044511/54646383299652401923600000000000000 : ℚ)
def bound212 : ℚ := (2175195436182685983736866209078314155341/341539895622827512022500000000000000000000 : ℚ)
theorem bin_212 (N top : ℕ) (ht : 212 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 212, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound212:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid24 row_valid24 row_density24
    (by norm_num) (by norm_num at he ⊢; exact he) N top 212 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee24).A = coeffA212 := by rfl
  have hb : (fee24).C + (fee24).D*(212/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB212 := by
    norm_num [fee24,coeffB212]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 212, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA212:ℝ)*(∑ q ∈ primeBin top 212, 1/(q.totient:ℝ)) + (primeBin top 212).card*(coeffB212:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 212) (PrunedLateEndpoints.endpoint 211+1) (PrunedLateEndpoints.endpoint 212+1)
    coeffA212 coeffB212 (by norm_num [coeffA212]) (by norm_num [coeffB212])
    (fun q hq => RunOneLateReweight.old_bin_range top 212 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord212.blocks PrunedLateWord212.adjacent_checked PrunedLateWord212.blocks_checked
    RunOneMoments208To215.reciprocal212 RunOneMoments208To215.count212 RunOneMoments208To215.reciprocal212_checked RunOneMoments208To215.count212_checked
  have hb : (coeffA212:ℝ)*((RunOneMoments208To215.reciprocal212:ℝ)/10^12) +
      (RunOneMoments208To215.count212:ℝ)*(coeffB212:ℝ) = (bound212:ℝ) := by
    norm_num [coeffA212, coeffB212, bound212, RunOneMoments208To215.reciprocal212, RunOneMoments208To215.count212]
  exact (hs.trans hf).trans_eq hb

def selected213 : Fin 532 := 3
def coeffA213 : ℚ := (6176783357/5000000000 : ℚ)
def coeffB213 : ℚ := (10083511717466316928397341811/43717106639721921538880000000000000 : ℚ)
def bound213 : ℚ := (4442096634321131465443430266361127990457/683079791245655024045000000000000000000000 : ℚ)
theorem bin_213 (N top : ℕ) (ht : 213 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 213, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound213:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid24 row_valid24 row_density24
    (by norm_num) (by norm_num at he ⊢; exact he) N top 213 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee24).A = coeffA213 := by rfl
  have hb : (fee24).C + (fee24).D*(213/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB213 := by
    norm_num [fee24,coeffB213]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 213, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA213:ℝ)*(∑ q ∈ primeBin top 213, 1/(q.totient:ℝ)) + (primeBin top 213).card*(coeffB213:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 213) (PrunedLateEndpoints.endpoint 212+1) (PrunedLateEndpoints.endpoint 213+1)
    coeffA213 coeffB213 (by norm_num [coeffA213]) (by norm_num [coeffB213])
    (fun q hq => RunOneLateReweight.old_bin_range top 213 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord213.blocks PrunedLateWord213.adjacent_checked PrunedLateWord213.blocks_checked
    RunOneMoments208To215.reciprocal213 RunOneMoments208To215.count213 RunOneMoments208To215.reciprocal213_checked RunOneMoments208To215.count213_checked
  have hb : (coeffA213:ℝ)*((RunOneMoments208To215.reciprocal213:ℝ)/10^12) +
      (RunOneMoments208To215.count213:ℝ)*(coeffB213:ℝ) = (bound213:ℝ) := by
    norm_num [coeffA213, coeffB213, bound213, RunOneMoments208To215.reciprocal213, RunOneMoments208To215.count213]
  exact (hs.trans hf).trans_eq hb

private def row23 : ChenSections.LowerRowProof.Row := ⟨33/8,18,2,8,1,false,0⟩
private def fee23 : ChenSections.LowerRowProof.FeeBounds := ⟨(1272745547/1000000000 : ℚ),(1123303/25000000000000 : ℚ),(930529/100000000000000 : ℚ)⟩
private theorem row_valid23 : Section4Integration.SecondCellSeventeenRows.validBlocks row23 = true := by decide +kernel
private theorem row_density23 : ChenSections.LowerRowProof.blockDensity (Section4Integration.SecondCellSeventeenRows.tailBlock row23.k row23.m) < 1 := by decide +kernel
private theorem fee_checked23 : Section4Integration.RunOneEarlyDirectedBounds.feesCheck (191/4) 23376565894 row23 fee23 = true := by decide +kernel
private theorem fee_valid23 : Section4Integration.RunOneEarlyVerifier.FeesValid (191/4) row23 fee23 :=
  Section4Integration.RunOneEarlyDirectedBounds.fees_sound fee_checked23

def selected214 : Fin 532 := 3
def coeffA214 : ℚ := (1272745547/1000000000 : ℚ)
def coeffB214 : ℚ := (18513142584426957213847645891/109292766599304803847200000000000000 : ℚ)
def bound214 : ℚ := (108980214978429196083537330114980187709/17076994781141375601125000000000000000000 : ℚ)
theorem bin_214 (N top : ℕ) (ht : 214 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 214, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound214:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid23 row_valid23 row_density23
    (by norm_num) (by norm_num at he ⊢; exact he) N top 214 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee23).A = coeffA214 := by rfl
  have hb : (fee23).C + (fee23).D*(214/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB214 := by
    norm_num [fee23,coeffB214]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 214, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA214:ℝ)*(∑ q ∈ primeBin top 214, 1/(q.totient:ℝ)) + (primeBin top 214).card*(coeffB214:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 214) (PrunedLateEndpoints.endpoint 213+1) (PrunedLateEndpoints.endpoint 214+1)
    coeffA214 coeffB214 (by norm_num [coeffA214]) (by norm_num [coeffB214])
    (fun q hq => RunOneLateReweight.old_bin_range top 214 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord214.blocks PrunedLateWord214.adjacent_checked PrunedLateWord214.blocks_checked
    RunOneMoments208To215.reciprocal214 RunOneMoments208To215.count214 RunOneMoments208To215.reciprocal214_checked RunOneMoments208To215.count214_checked
  have hb : (coeffA214:ℝ)*((RunOneMoments208To215.reciprocal214:ℝ)/10^12) +
      (RunOneMoments208To215.count214:ℝ)*(coeffB214:ℝ) = (bound214:ℝ) := by
    norm_num [coeffA214, coeffB214, bound214, RunOneMoments208To215.reciprocal214, RunOneMoments208To215.count214]
  exact (hs.trans hf).trans_eq hb

def selected215 : Fin 532 := 3
def coeffA215 : ℚ := (1272745547/1000000000 : ℚ)
def coeffB215 : ℚ := (37153410279867520052469205743/218585533198609607694400000000000000 : ℚ)
def bound215 : ℚ := (88580867222355584062993965424022949063/13661595824913100480900000000000000000000 : ℚ)
theorem bin_215 (N top : ℕ) (ht : 215 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 215, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound215:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid23 row_valid23 row_density23
    (by norm_num) (by norm_num at he ⊢; exact he) N top 215 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee23).A = coeffA215 := by rfl
  have hb : (fee23).C + (fee23).D*(215/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB215 := by
    norm_num [fee23,coeffB215]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 215, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA215:ℝ)*(∑ q ∈ primeBin top 215, 1/(q.totient:ℝ)) + (primeBin top 215).card*(coeffB215:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 215) (PrunedLateEndpoints.endpoint 214+1) (PrunedLateEndpoints.endpoint 215+1)
    coeffA215 coeffB215 (by norm_num [coeffA215]) (by norm_num [coeffB215])
    (fun q hq => RunOneLateReweight.old_bin_range top 215 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord215.blocks PrunedLateWord215.adjacent_checked PrunedLateWord215.blocks_checked
    RunOneMoments208To215.reciprocal215 RunOneMoments208To215.count215 RunOneMoments208To215.reciprocal215_checked RunOneMoments208To215.count215_checked
  have hb : (coeffA215:ℝ)*((RunOneMoments208To215.reciprocal215:ℝ)/10^12) +
      (RunOneMoments208To215.count215:ℝ)*(coeffB215:ℝ) = (bound215:ℝ) := by
    norm_num [coeffA215, coeffB215, bound215, RunOneMoments208To215.reciprocal215, RunOneMoments208To215.count215]
  exact (hs.trans hf).trans_eq hb

def selected216 : Fin 532 := 3
def coeffA216 : ℚ := (1272745547/1000000000 : ℚ)
def coeffB216 : ℚ := (4660066923860140709655389963/27323191649826200961800000000000000 : ℚ)
def bound216 : ℚ := (886244571734417299355070767414799045359/136615958249131004809000000000000000000000 : ℚ)
theorem bin_216 (N top : ℕ) (ht : 216 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 216, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound216:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid23 row_valid23 row_density23
    (by norm_num) (by norm_num at he ⊢; exact he) N top 216 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee23).A = coeffA216 := by rfl
  have hb : (fee23).C + (fee23).D*(216/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB216 := by
    norm_num [fee23,coeffB216]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 216, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA216:ℝ)*(∑ q ∈ primeBin top 216, 1/(q.totient:ℝ)) + (primeBin top 216).card*(coeffB216:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 216) (PrunedLateEndpoints.endpoint 215+1) (PrunedLateEndpoints.endpoint 216+1)
    coeffA216 coeffB216 (by norm_num [coeffA216]) (by norm_num [coeffB216])
    (fun q hq => RunOneLateReweight.old_bin_range top 216 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord216.blocks PrunedLateWord216.adjacent_checked PrunedLateWord216.blocks_checked
    RunOneMoments216To223.reciprocal216 RunOneMoments216To223.count216 RunOneMoments216To223.reciprocal216_checked RunOneMoments216To223.count216_checked
  have hb : (coeffA216:ℝ)*((RunOneMoments216To223.reciprocal216:ℝ)/10^12) +
      (RunOneMoments216To223.count216:ℝ)*(coeffB216:ℝ) = (bound216:ℝ) := by
    norm_num [coeffA216, coeffB216, bound216, RunOneMoments216To223.reciprocal216, RunOneMoments216To223.count216]
  exact (hs.trans hf).trans_eq hb

def selected217 : Fin 532 := 3
def coeffA217 : ℚ := (1272745547/1000000000 : ℚ)
def coeffB217 : ℚ := (7481532100378946260403406733/43717106639721921538880000000000000 : ℚ)
def bound217 : ℚ := (880131726166331851523980182243548755441/136615958249131004809000000000000000000000 : ℚ)
theorem bin_217 (N top : ℕ) (ht : 217 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 217, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound217:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid23 row_valid23 row_density23
    (by norm_num) (by norm_num at he ⊢; exact he) N top 217 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee23).A = coeffA217 := by rfl
  have hb : (fee23).C + (fee23).D*(217/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB217 := by
    norm_num [fee23,coeffB217]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 217, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA217:ℝ)*(∑ q ∈ primeBin top 217, 1/(q.totient:ℝ)) + (primeBin top 217).card*(coeffB217:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 217) (PrunedLateEndpoints.endpoint 216+1) (PrunedLateEndpoints.endpoint 217+1)
    coeffA217 coeffB217 (by norm_num [coeffA217]) (by norm_num [coeffB217])
    (fun q hq => RunOneLateReweight.old_bin_range top 217 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord217.blocks PrunedLateWord217.adjacent_checked PrunedLateWord217.blocks_checked
    RunOneMoments216To223.reciprocal217 RunOneMoments216To223.count217 RunOneMoments216To223.reciprocal217_checked RunOneMoments216To223.count217_checked
  have hb : (coeffA217:ℝ)*((RunOneMoments216To223.reciprocal217:ℝ)/10^12) +
      (RunOneMoments216To223.count217:ℝ)*(coeffB217:ℝ) = (bound217:ℝ) := by
    norm_num [coeffA217, coeffB217, bound217, RunOneMoments216To223.reciprocal217, RunOneMoments216To223.count217]
  exact (hs.trans hf).trans_eq hb

def selected218 : Fin 532 := 3
def coeffA218 : ℚ := (1272745547/1000000000 : ℚ)
def coeffB218 : ℚ := (18767392806454168463395473813/109292766599304803847200000000000000 : ℚ)
def bound218 : ℚ := (446314830340302650414768271376556243197/68307979124565502404500000000000000000000 : ℚ)
theorem bin_218 (N top : ℕ) (ht : 218 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 218, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound218:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid23 row_valid23 row_density23
    (by norm_num) (by norm_num at he ⊢; exact he) N top 218 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee23).A = coeffA218 := by rfl
  have hb : (fee23).C + (fee23).D*(218/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB218 := by
    norm_num [fee23,coeffB218]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 218, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA218:ℝ)*(∑ q ∈ primeBin top 218, 1/(q.totient:ℝ)) + (primeBin top 218).card*(coeffB218:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 218) (PrunedLateEndpoints.endpoint 217+1) (PrunedLateEndpoints.endpoint 218+1)
    coeffA218 coeffB218 (by norm_num [coeffA218]) (by norm_num [coeffB218])
    (fun q hq => RunOneLateReweight.old_bin_range top 218 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord218.blocks PrunedLateWord218.adjacent_checked PrunedLateWord218.blocks_checked
    RunOneMoments216To223.reciprocal218 RunOneMoments216To223.count218 RunOneMoments216To223.reciprocal218_checked RunOneMoments216To223.count218_checked
  have hb : (coeffA218:ℝ)*((RunOneMoments216To223.reciprocal218:ℝ)/10^12) +
      (RunOneMoments216To223.count218:ℝ)*(coeffB218:ℝ) = (bound218:ℝ) := by
    norm_num [coeffA218, coeffB218, bound218, RunOneMoments216To223.reciprocal218, RunOneMoments216To223.count218]
  exact (hs.trans hf).trans_eq hb

def selected219 : Fin 532 := 3
def coeffA219 : ℚ := (1272745547/1000000000 : ℚ)
def coeffB219 : ℚ := (37661910723921942551564861587/218585533198609607694400000000000000 : ℚ)
def bound219 : ℚ := (443270934213943289740598350197393976011/68307979124565502404500000000000000000000 : ℚ)
theorem bin_219 (N top : ℕ) (ht : 219 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 219, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound219:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid23 row_valid23 row_density23
    (by norm_num) (by norm_num at he ⊢; exact he) N top 219 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee23).A = coeffA219 := by rfl
  have hb : (fee23).C + (fee23).D*(219/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB219 := by
    norm_num [fee23,coeffB219]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 219, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA219:ℝ)*(∑ q ∈ primeBin top 219, 1/(q.totient:ℝ)) + (primeBin top 219).card*(coeffB219:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 219) (PrunedLateEndpoints.endpoint 218+1) (PrunedLateEndpoints.endpoint 219+1)
    coeffA219 coeffB219 (by norm_num [coeffA219]) (by norm_num [coeffB219])
    (fun q hq => RunOneLateReweight.old_bin_range top 219 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord219.blocks PrunedLateWord219.adjacent_checked PrunedLateWord219.blocks_checked
    RunOneMoments216To223.reciprocal219 RunOneMoments216To223.count219 RunOneMoments216To223.reciprocal219_checked RunOneMoments216To223.count219_checked
  have hb : (coeffA219:ℝ)*((RunOneMoments216To223.reciprocal219:ℝ)/10^12) +
      (RunOneMoments216To223.count219:ℝ)*(coeffB219:ℝ) = (bound219:ℝ) := by
    norm_num [coeffA219, coeffB219, bound219, RunOneMoments216To223.reciprocal219, RunOneMoments216To223.count219]
  exact (hs.trans hf).trans_eq hb

def selected220 : Fin 532 := 3
def coeffA220 : ℚ := (1272745547/1000000000 : ℚ)
def coeffB220 : ℚ := (9447258958733887044084693887/54646383299652401923600000000000000 : ℚ)
def bound220 : ℚ := (444675374554781157978949126637904203351/68307979124565502404500000000000000000000 : ℚ)
theorem bin_220 (N top : ℕ) (ht : 220 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 220, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound220:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid23 row_valid23 row_density23
    (by norm_num) (by norm_num at he ⊢; exact he) N top 220 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee23).A = coeffA220 := by rfl
  have hb : (fee23).C + (fee23).D*(220/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB220 := by
    norm_num [fee23,coeffB220]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 220, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA220:ℝ)*(∑ q ∈ primeBin top 220, 1/(q.totient:ℝ)) + (primeBin top 220).card*(coeffB220:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 220) (PrunedLateEndpoints.endpoint 219+1) (PrunedLateEndpoints.endpoint 220+1)
    coeffA220 coeffB220 (by norm_num [coeffA220]) (by norm_num [coeffB220])
    (fun q hq => RunOneLateReweight.old_bin_range top 220 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord220.blocks PrunedLateWord220.adjacent_checked PrunedLateWord220.blocks_checked
    RunOneMoments216To223.reciprocal220 RunOneMoments216To223.count220 RunOneMoments216To223.reciprocal220_checked RunOneMoments216To223.count220_checked
  have hb : (coeffA220:ℝ)*((RunOneMoments216To223.reciprocal220:ℝ)/10^12) +
      (RunOneMoments216To223.count220:ℝ)*(coeffB220:ℝ) = (bound220:ℝ) := by
    norm_num [coeffA220, coeffB220, bound220, RunOneMoments216To223.reciprocal220, RunOneMoments216To223.count220]
  exact (hs.trans hf).trans_eq hb

def selected221 : Fin 532 := 3
def coeffA221 : ℚ := (1272745547/1000000000 : ℚ)
def coeffB221 : ℚ := (37916160945949153801112689509/218585533198609607694400000000000000 : ℚ)
def bound221 : ℚ := (110183615623457338376959419904445160859/17076994781141375601125000000000000000000 : ℚ)
theorem bin_221 (N top : ℕ) (ht : 221 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 221, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound221:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid23 row_valid23 row_density23
    (by norm_num) (by norm_num at he ⊢; exact he) N top 221 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee23).A = coeffA221 := by rfl
  have hb : (fee23).C + (fee23).D*(221/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB221 := by
    norm_num [fee23,coeffB221]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 221, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA221:ℝ)*(∑ q ∈ primeBin top 221, 1/(q.totient:ℝ)) + (primeBin top 221).card*(coeffB221:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 221) (PrunedLateEndpoints.endpoint 220+1) (PrunedLateEndpoints.endpoint 221+1)
    coeffA221 coeffB221 (by norm_num [coeffA221]) (by norm_num [coeffB221])
    (fun q hq => RunOneLateReweight.old_bin_range top 221 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord221.blocks PrunedLateWord221.adjacent_checked PrunedLateWord221.blocks_checked
    RunOneMoments216To223.reciprocal221 RunOneMoments216To223.count221 RunOneMoments216To223.reciprocal221_checked RunOneMoments216To223.count221_checked
  have hb : (coeffA221:ℝ)*((RunOneMoments216To223.reciprocal221:ℝ)/10^12) +
      (RunOneMoments216To223.count221:ℝ)*(coeffB221:ℝ) = (bound221:ℝ) := by
    norm_num [coeffA221, coeffB221, bound221, RunOneMoments216To223.reciprocal221, RunOneMoments216To223.count221]
  exact (hs.trans hf).trans_eq hb

private def row22 : ChenSections.LowerRowProof.Row := ⟨33/8,18,2,7,1,false,0⟩
private def fee22 : ChenSections.LowerRowProof.FeeBounds := ⟨(6623887567/5000000000 : ℚ),(740499/25000000000000 : ℚ),(4169/625000000000 : ℚ)⟩
private theorem row_valid22 : Section4Integration.SecondCellSeventeenRows.validBlocks row22 = true := by decide +kernel
private theorem row_density22 : ChenSections.LowerRowProof.blockDensity (Section4Integration.SecondCellSeventeenRows.tailBlock row22.k row22.m) < 1 := by decide +kernel
private theorem fee_checked22 : Section4Integration.RunOneEarlyDirectedBounds.feesCheck (191/4) 23376565894 row22 fee22 = true := by decide +kernel
private theorem fee_valid22 : Section4Integration.RunOneEarlyVerifier.FeesValid (191/4) row22 fee22 :=
  Section4Integration.RunOneEarlyDirectedBounds.fees_sound fee_checked22

def selected222 : Fin 532 := 3
def coeffA222 : ℚ := (6623887567/5000000000 : ℚ)
def coeffB222 : ℚ := (208632650823523166601049923/1707699478114137560112500000000000 : ℚ)
def bound222 : ℚ := (559345695644741038225714743871317295187/85384973905706878005625000000000000000000 : ℚ)
theorem bin_222 (N top : ℕ) (ht : 222 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 222, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound222:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid22 row_valid22 row_density22
    (by norm_num) (by norm_num at he ⊢; exact he) N top 222 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee22).A = coeffA222 := by rfl
  have hb : (fee22).C + (fee22).D*(222/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB222 := by
    norm_num [fee22,coeffB222]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 222, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA222:ℝ)*(∑ q ∈ primeBin top 222, 1/(q.totient:ℝ)) + (primeBin top 222).card*(coeffB222:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 222) (PrunedLateEndpoints.endpoint 221+1) (PrunedLateEndpoints.endpoint 222+1)
    coeffA222 coeffB222 (by norm_num [coeffA222]) (by norm_num [coeffB222])
    (fun q hq => RunOneLateReweight.old_bin_range top 222 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord222.blocks PrunedLateWord222.adjacent_checked PrunedLateWord222.blocks_checked
    RunOneMoments216To223.reciprocal222 RunOneMoments216To223.count222 RunOneMoments216To223.reciprocal222_checked RunOneMoments216To223.count222_checked
  have hb : (coeffA222:ℝ)*((RunOneMoments216To223.reciprocal222:ℝ)/10^12) +
      (RunOneMoments216To223.count222:ℝ)*(coeffB222:ℝ) = (bound222:ℝ) := by
    norm_num [coeffA222, coeffB222, bound222, RunOneMoments216To223.reciprocal222, RunOneMoments216To223.count222]
  exact (hs.trans hf).trans_eq hb

def selected223 : Fin 532 := 3
def coeffA223 : ℚ := (6623887567/5000000000 : ℚ)
def coeffB223 : ℚ := (837378362943795802199443297/6830797912456550240450000000000000 : ℚ)
def bound223 : ℚ := (2250088500573341385326709146179259578057/341539895622827512022500000000000000000000 : ℚ)
theorem bin_223 (N top : ℕ) (ht : 223 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 223, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound223:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid22 row_valid22 row_density22
    (by norm_num) (by norm_num at he ⊢; exact he) N top 223 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee22).A = coeffA223 := by rfl
  have hb : (fee22).C + (fee22).D*(223/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB223 := by
    norm_num [fee22,coeffB223]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 223, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA223:ℝ)*(∑ q ∈ primeBin top 223, 1/(q.totient:ℝ)) + (primeBin top 223).card*(coeffB223:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 223) (PrunedLateEndpoints.endpoint 222+1) (PrunedLateEndpoints.endpoint 223+1)
    coeffA223 coeffB223 (by norm_num [coeffA223]) (by norm_num [coeffB223])
    (fun q hq => RunOneLateReweight.old_bin_range top 223 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord223.blocks PrunedLateWord223.adjacent_checked PrunedLateWord223.blocks_checked
    RunOneMoments216To223.reciprocal223 RunOneMoments216To223.count223 RunOneMoments216To223.reciprocal223_checked RunOneMoments216To223.count223_checked
  have hb : (coeffA223:ℝ)*((RunOneMoments216To223.reciprocal223:ℝ)/10^12) +
      (RunOneMoments216To223.count223:ℝ)*(coeffB223:ℝ) = (bound223:ℝ) := by
    norm_num [coeffA223, coeffB223, bound223, RunOneMoments216To223.reciprocal223, RunOneMoments216To223.count223]
  exact (hs.trans hf).trans_eq hb

def selected224 : Fin 532 := 3
def coeffA224 : ℚ := (6623887567/5000000000 : ℚ)
def coeffB224 : ℚ := (420113061296749468997343451/3415398956228275120225000000000000 : ℚ)
def bound224 : ℚ := (4517103504372112279527588091091210255219/683079791245655024045000000000000000000000 : ℚ)
theorem bin_224 (N top : ℕ) (ht : 224 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 224, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound224:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid22 row_valid22 row_density22
    (by norm_num) (by norm_num at he ⊢; exact he) N top 224 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee22).A = coeffA224 := by rfl
  have hb : (fee22).C + (fee22).D*(224/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB224 := by
    norm_num [fee22,coeffB224]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 224, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA224:ℝ)*(∑ q ∈ primeBin top 224, 1/(q.totient:ℝ)) + (primeBin top 224).card*(coeffB224:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 224) (PrunedLateEndpoints.endpoint 223+1) (PrunedLateEndpoints.endpoint 224+1)
    coeffA224 coeffB224 (by norm_num [coeffA224]) (by norm_num [coeffB224])
    (fun q hq => RunOneLateReweight.old_bin_range top 224 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord224.blocks PrunedLateWord224.adjacent_checked PrunedLateWord224.blocks_checked
    RunOneMoments224To231.reciprocal224 RunOneMoments224To231.count224 RunOneMoments224To231.reciprocal224_checked RunOneMoments224To231.count224_checked
  have hb : (coeffA224:ℝ)*((RunOneMoments224To231.reciprocal224:ℝ)/10^12) +
      (RunOneMoments224To231.count224:ℝ)*(coeffB224:ℝ) = (bound224:ℝ) := by
    norm_num [coeffA224, coeffB224, bound224, RunOneMoments224To231.reciprocal224, RunOneMoments224To231.count224]
  exact (hs.trans hf).trans_eq hb

def selected225 : Fin 532 := 3
def coeffA225 : ℚ := (6623887567/5000000000 : ℚ)
def coeffB225 : ℚ := (843073882243202073789930507/6830797912456550240450000000000000 : ℚ)
def bound225 : ℚ := (4476221685775586171189776339176597233037/683079791245655024045000000000000000000000 : ℚ)
theorem bin_225 (N top : ℕ) (ht : 225 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 225, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound225:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid22 row_valid22 row_density22
    (by norm_num) (by norm_num at he ⊢; exact he) N top 225 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee22).A = coeffA225 := by rfl
  have hb : (fee22).C + (fee22).D*(225/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB225 := by
    norm_num [fee22,coeffB225]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 225, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA225:ℝ)*(∑ q ∈ primeBin top 225, 1/(q.totient:ℝ)) + (primeBin top 225).card*(coeffB225:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 225) (PrunedLateEndpoints.endpoint 224+1) (PrunedLateEndpoints.endpoint 225+1)
    coeffA225 coeffB225 (by norm_num [coeffA225]) (by norm_num [coeffB225])
    (fun q hq => RunOneLateReweight.old_bin_range top 225 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord225.blocks PrunedLateWord225.adjacent_checked PrunedLateWord225.blocks_checked
    RunOneMoments224To231.reciprocal225 RunOneMoments224To231.count225 RunOneMoments224To231.reciprocal225_checked RunOneMoments224To231.count225_checked
  have hb : (coeffA225:ℝ)*((RunOneMoments224To231.reciprocal225:ℝ)/10^12) +
      (RunOneMoments224To231.count225:ℝ)*(coeffB225:ℝ) = (bound225:ℝ) := by
    norm_num [coeffA225, coeffB225, bound225, RunOneMoments224To231.reciprocal225, RunOneMoments224To231.count225]
  exact (hs.trans hf).trans_eq hb

def selected226 : Fin 532 := 3
def coeffA226 : ℚ := (6623887567/5000000000 : ℚ)
def coeffB226 : ℚ := (26435051309153287799536691/213462434764267195014062500000000 : ℚ)
def bound226 : ℚ := (1122712622432012701207328466823592785973/170769947811413756011250000000000000000000 : ℚ)
theorem bin_226 (N top : ℕ) (ht : 226 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 226, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound226:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid22 row_valid22 row_density22
    (by norm_num) (by norm_num at he ⊢; exact he) N top 226 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee22).A = coeffA226 := by rfl
  have hb : (fee22).C + (fee22).D*(226/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB226 := by
    norm_num [fee22,coeffB226]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 226, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA226:ℝ)*(∑ q ∈ primeBin top 226, 1/(q.totient:ℝ)) + (primeBin top 226).card*(coeffB226:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 226) (PrunedLateEndpoints.endpoint 225+1) (PrunedLateEndpoints.endpoint 226+1)
    coeffA226 coeffB226 (by norm_num [coeffA226]) (by norm_num [coeffB226])
    (fun q hq => RunOneLateReweight.old_bin_range top 226 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord226.blocks PrunedLateWord226.adjacent_checked PrunedLateWord226.blocks_checked
    RunOneMoments224To231.reciprocal226 RunOneMoments224To231.count226 RunOneMoments224To231.reciprocal226_checked RunOneMoments224To231.count226_checked
  have hb : (coeffA226:ℝ)*((RunOneMoments224To231.reciprocal226:ℝ)/10^12) +
      (RunOneMoments224To231.count226:ℝ)*(coeffB226:ℝ) = (bound226:ℝ) := by
    norm_num [coeffA226, coeffB226, bound226, RunOneMoments224To231.reciprocal226, RunOneMoments224To231.count226]
  exact (hs.trans hf).trans_eq hb

def selected227 : Fin 532 := 3
def coeffA227 : ℚ := (6623887567/5000000000 : ℚ)
def coeffB227 : ℚ := (848769401542608345380417717/6830797912456550240450000000000000 : ℚ)
def bound227 : ℚ := (2265316335334073515030449633023741676323/341539895622827512022500000000000000000000 : ℚ)
theorem bin_227 (N top : ℕ) (ht : 227 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 227, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound227:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid22 row_valid22 row_density22
    (by norm_num) (by norm_num at he ⊢; exact he) N top 227 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee22).A = coeffA227 := by rfl
  have hb : (fee22).C + (fee22).D*(227/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB227 := by
    norm_num [fee22,coeffB227]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 227, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA227:ℝ)*(∑ q ∈ primeBin top 227, 1/(q.totient:ℝ)) + (primeBin top 227).card*(coeffB227:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 227) (PrunedLateEndpoints.endpoint 226+1) (PrunedLateEndpoints.endpoint 227+1)
    coeffA227 coeffB227 (by norm_num [coeffA227]) (by norm_num [coeffB227])
    (fun q hq => RunOneLateReweight.old_bin_range top 227 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord227.blocks PrunedLateWord227.adjacent_checked PrunedLateWord227.blocks_checked
    RunOneMoments224To231.reciprocal227 RunOneMoments224To231.count227 RunOneMoments224To231.reciprocal227_checked RunOneMoments224To231.count227_checked
  have hb : (coeffA227:ℝ)*((RunOneMoments224To231.reciprocal227:ℝ)/10^12) +
      (RunOneMoments224To231.count227:ℝ)*(coeffB227:ℝ) = (bound227:ℝ) := by
    norm_num [coeffA227, coeffB227, bound227, RunOneMoments224To231.reciprocal227, RunOneMoments224To231.count227]
  exact (hs.trans hf).trans_eq hb

def selected228 : Fin 532 := 3
def coeffA228 : ℚ := (6623887567/5000000000 : ℚ)
def coeffB228 : ℚ := (425808580596155740587830661/3415398956228275120225000000000000 : ℚ)
def bound228 : ℚ := (4535375946312775256949027655547304750931/683079791245655024045000000000000000000000 : ℚ)
theorem bin_228 (N top : ℕ) (ht : 228 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 228, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound228:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid22 row_valid22 row_density22
    (by norm_num) (by norm_num at he ⊢; exact he) N top 228 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee22).A = coeffA228 := by rfl
  have hb : (fee22).C + (fee22).D*(228/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB228 := by
    norm_num [fee22,coeffB228]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 228, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA228:ℝ)*(∑ q ∈ primeBin top 228, 1/(q.totient:ℝ)) + (primeBin top 228).card*(coeffB228:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 228) (PrunedLateEndpoints.endpoint 227+1) (PrunedLateEndpoints.endpoint 228+1)
    coeffA228 coeffB228 (by norm_num [coeffA228]) (by norm_num [coeffB228])
    (fun q hq => RunOneLateReweight.old_bin_range top 228 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord228.blocks PrunedLateWord228.adjacent_checked PrunedLateWord228.blocks_checked
    RunOneMoments224To231.reciprocal228 RunOneMoments224To231.count228 RunOneMoments224To231.reciprocal228_checked RunOneMoments224To231.count228_checked
  have hb : (coeffA228:ℝ)*((RunOneMoments224To231.reciprocal228:ℝ)/10^12) +
      (RunOneMoments224To231.count228:ℝ)*(coeffB228:ℝ) = (bound228:ℝ) := by
    norm_num [coeffA228, coeffB228, bound228, RunOneMoments224To231.reciprocal228, RunOneMoments224To231.count228]
  exact (hs.trans hf).trans_eq hb

def selected229 : Fin 532 := 3
def coeffA229 : ℚ := (6623887567/5000000000 : ℚ)
def coeffB229 : ℚ := (854464920842014616970904927/6830797912456550240450000000000000 : ℚ)
def bound229 : ℚ := (4539692524565409148743751585372405229773/683079791245655024045000000000000000000000 : ℚ)
theorem bin_229 (N top : ℕ) (ht : 229 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 229, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound229:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid22 row_valid22 row_density22
    (by norm_num) (by norm_num at he ⊢; exact he) N top 229 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee22).A = coeffA229 := by rfl
  have hb : (fee22).C + (fee22).D*(229/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB229 := by
    norm_num [fee22,coeffB229]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 229, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA229:ℝ)*(∑ q ∈ primeBin top 229, 1/(q.totient:ℝ)) + (primeBin top 229).card*(coeffB229:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 229) (PrunedLateEndpoints.endpoint 228+1) (PrunedLateEndpoints.endpoint 229+1)
    coeffA229 coeffB229 (by norm_num [coeffA229]) (by norm_num [coeffB229])
    (fun q hq => RunOneLateReweight.old_bin_range top 229 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord229.blocks PrunedLateWord229.adjacent_checked PrunedLateWord229.blocks_checked
    RunOneMoments224To231.reciprocal229 RunOneMoments224To231.count229 RunOneMoments224To231.reciprocal229_checked RunOneMoments224To231.count229_checked
  have hb : (coeffA229:ℝ)*((RunOneMoments224To231.reciprocal229:ℝ)/10^12) +
      (RunOneMoments224To231.count229:ℝ)*(coeffB229:ℝ) = (bound229:ℝ) := by
    norm_num [coeffA229, coeffB229, bound229, RunOneMoments224To231.reciprocal229, RunOneMoments224To231.count229]
  exact (hs.trans hf).trans_eq hb

private def row21 : ChenSections.LowerRowProof.Row := ⟨33/8,18,2,6,1,false,0⟩
private def fee21 : ChenSections.LowerRowProof.FeeBounds := ⟨(13950138789/10000000000 : ℚ),(900291/50000000000000 : ℚ),(454631/100000000000000 : ℚ)⟩
private theorem row_valid21 : Section4Integration.SecondCellSeventeenRows.validBlocks row21 = true := by decide +kernel
private theorem row_density21 : ChenSections.LowerRowProof.blockDensity (Section4Integration.SecondCellSeventeenRows.tailBlock row21.k row21.m) < 1 := by decide +kernel
private theorem fee_checked21 : Section4Integration.RunOneEarlyDirectedBounds.feesCheck (191/4) 23376565894 row21 fee21 = true := by decide +kernel
private theorem fee_valid21 : Section4Integration.RunOneEarlyVerifier.FeesValid (191/4) row21 fee21 :=
  Section4Integration.RunOneEarlyDirectedBounds.fees_sound fee_checked21

def selected230 : Fin 532 := 3
def coeffA230 : ℚ := (13950138789/10000000000 : ℚ)
def coeffB230 : ℚ := (9110538601885772375649845789/109292766599304803847200000000000000 : ℚ)
def bound230 : ℚ := (9152562398352521895797152905130929607201/1366159582491310048090000000000000000000000 : ℚ)
theorem bin_230 (N top : ℕ) (ht : 230 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 230, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound230:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid21 row_valid21 row_density21
    (by norm_num) (by norm_num at he ⊢; exact he) N top 230 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee21).A = coeffA230 := by rfl
  have hb : (fee21).C + (fee21).D*(230/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB230 := by
    norm_num [fee21,coeffB230]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 230, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA230:ℝ)*(∑ q ∈ primeBin top 230, 1/(q.totient:ℝ)) + (primeBin top 230).card*(coeffB230:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 230) (PrunedLateEndpoints.endpoint 229+1) (PrunedLateEndpoints.endpoint 230+1)
    coeffA230 coeffB230 (by norm_num [coeffA230]) (by norm_num [coeffB230])
    (fun q hq => RunOneLateReweight.old_bin_range top 230 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord230.blocks PrunedLateWord230.adjacent_checked PrunedLateWord230.blocks_checked
    RunOneMoments224To231.reciprocal230 RunOneMoments224To231.count230 RunOneMoments224To231.reciprocal230_checked RunOneMoments224To231.count230_checked
  have hb : (coeffA230:ℝ)*((RunOneMoments224To231.reciprocal230:ℝ)/10^12) +
      (RunOneMoments224To231.count230:ℝ)*(coeffB230:ℝ) = (bound230:ℝ) := by
    norm_num [coeffA230, coeffB230, bound230, RunOneMoments224To231.reciprocal230, RunOneMoments224To231.count230]
  exact (hs.trans hf).trans_eq hb

def selected231 : Fin 532 := 15
def coeffA231 : ℚ := (13950138789/10000000000 : ℚ)
def coeffB231 : ℚ := (18283187053486305429147012057/218585533198609607694400000000000000 : ℚ)
def bound231 : ℚ := (9165488493483847225498513831594408598391/1366159582491310048090000000000000000000000 : ℚ)
theorem bin_231 (N top : ℕ) (ht : 231 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 231, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound231:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid21 row_valid21 row_density21
    (by norm_num) (by norm_num at he ⊢; exact he) N top 231 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee21).A = coeffA231 := by rfl
  have hb : (fee21).C + (fee21).D*(231/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB231 := by
    norm_num [fee21,coeffB231]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 231, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA231:ℝ)*(∑ q ∈ primeBin top 231, 1/(q.totient:ℝ)) + (primeBin top 231).card*(coeffB231:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 231) (PrunedLateEndpoints.endpoint 230+1) (PrunedLateEndpoints.endpoint 231+1)
    coeffA231 coeffB231 (by norm_num [coeffA231]) (by norm_num [coeffB231])
    (fun q hq => RunOneLateReweight.old_bin_range top 231 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord231.blocks PrunedLateWord231.adjacent_checked PrunedLateWord231.blocks_checked
    RunOneMoments224To231.reciprocal231 RunOneMoments224To231.count231 RunOneMoments224To231.reciprocal231_checked RunOneMoments224To231.count231_checked
  have hb : (coeffA231:ℝ)*((RunOneMoments224To231.reciprocal231:ℝ)/10^12) +
      (RunOneMoments224To231.count231:ℝ)*(coeffB231:ℝ) = (bound231:ℝ) := by
    norm_num [coeffA231, coeffB231, bound231, RunOneMoments224To231.reciprocal231, RunOneMoments224To231.count231]
  exact (hs.trans hf).trans_eq hb

def selected232 : Fin 532 := 15
def coeffA232 : ℚ := (13950138789/10000000000 : ℚ)
def coeffB232 : ℚ := (2293162112900133263374291567/27323191649826200961800000000000000 : ℚ)
def bound232 : ℚ := (9180579802383760170576653249522590267677/1366159582491310048090000000000000000000000 : ℚ)
theorem bin_232 (N top : ℕ) (ht : 232 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 232, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound232:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid21 row_valid21 row_density21
    (by norm_num) (by norm_num at he ⊢; exact he) N top 232 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee21).A = coeffA232 := by rfl
  have hb : (fee21).C + (fee21).D*(232/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB232 := by
    norm_num [fee21,coeffB232]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 232, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA232:ℝ)*(∑ q ∈ primeBin top 232, 1/(q.totient:ℝ)) + (primeBin top 232).card*(coeffB232:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 232) (PrunedLateEndpoints.endpoint 231+1) (PrunedLateEndpoints.endpoint 232+1)
    coeffA232 coeffB232 (by norm_num [coeffA232]) (by norm_num [coeffB232])
    (fun q hq => RunOneLateReweight.old_bin_range top 232 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord232.blocks PrunedLateWord232.adjacent_checked PrunedLateWord232.blocks_checked
    RunOneMoments232To239.reciprocal232 RunOneMoments232To239.count232 RunOneMoments232To239.reciprocal232_checked RunOneMoments232To239.count232_checked
  have hb : (coeffA232:ℝ)*((RunOneMoments232To239.reciprocal232:ℝ)/10^12) +
      (RunOneMoments232To239.count232:ℝ)*(coeffB232:ℝ) = (bound232:ℝ) := by
    norm_num [coeffA232, coeffB232, bound232, RunOneMoments232To239.reciprocal232, RunOneMoments232To239.count232]
  exact (hs.trans hf).trans_eq hb

def selected233 : Fin 532 := 15
def coeffA233 : ℚ := (13950138789/10000000000 : ℚ)
def coeffB233 : ℚ := (3681481350583165356968330603/43717106639721921538880000000000000 : ℚ)
def bound233 : ℚ := (1846444483172284072570976834680647649379/273231916498262009618000000000000000000000 : ℚ)
theorem bin_233 (N top : ℕ) (ht : 233 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 233, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound233:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid21 row_valid21 row_density21
    (by norm_num) (by norm_num at he ⊢; exact he) N top 233 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee21).A = coeffA233 := by rfl
  have hb : (fee21).C + (fee21).D*(233/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB233 := by
    norm_num [fee21,coeffB233]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 233, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA233:ℝ)*(∑ q ∈ primeBin top 233, 1/(q.totient:ℝ)) + (primeBin top 233).card*(coeffB233:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 233) (PrunedLateEndpoints.endpoint 232+1) (PrunedLateEndpoints.endpoint 233+1)
    coeffA233 coeffB233 (by norm_num [coeffA233]) (by norm_num [coeffB233])
    (fun q hq => RunOneLateReweight.old_bin_range top 233 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord233.blocks PrunedLateWord233.adjacent_checked PrunedLateWord233.blocks_checked
    RunOneMoments232To239.reciprocal233 RunOneMoments232To239.count233 RunOneMoments232To239.reciprocal233_checked RunOneMoments232To239.count233_checked
  have hb : (coeffA233:ℝ)*((RunOneMoments232To239.reciprocal233:ℝ)/10^12) +
      (RunOneMoments232To239.count233:ℝ)*(coeffB233:ℝ) = (bound233:ℝ) := by
    norm_num [coeffA233, coeffB233, bound233, RunOneMoments232To239.reciprocal233, RunOneMoments232To239.count233]
  exact (hs.trans hf).trans_eq hb

def selected234 : Fin 532 := 15
def coeffA234 : ℚ := (13950138789/10000000000 : ℚ)
def coeffB234 : ℚ := (9234758301315293731344486747/109292766599304803847200000000000000 : ℚ)
def bound234 : ℚ := (1844360156481567721823127825505474223649/273231916498262009618000000000000000000000 : ℚ)
theorem bin_234 (N top : ℕ) (ht : 234 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 234, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound234:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid21 row_valid21 row_density21
    (by norm_num) (by norm_num at he ⊢; exact he) N top 234 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee21).A = coeffA234 := by rfl
  have hb : (fee21).C + (fee21).D*(234/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB234 := by
    norm_num [fee21,coeffB234]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 234, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA234:ℝ)*(∑ q ∈ primeBin top 234, 1/(q.totient:ℝ)) + (primeBin top 234).card*(coeffB234:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 234) (PrunedLateEndpoints.endpoint 233+1) (PrunedLateEndpoints.endpoint 234+1)
    coeffA234 coeffB234 (by norm_num [coeffA234]) (by norm_num [coeffB234])
    (fun q hq => RunOneLateReweight.old_bin_range top 234 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord234.blocks PrunedLateWord234.adjacent_checked PrunedLateWord234.blocks_checked
    RunOneMoments232To239.reciprocal234 RunOneMoments232To239.count234 RunOneMoments232To239.reciprocal234_checked RunOneMoments232To239.count234_checked
  have hb : (coeffA234:ℝ)*((RunOneMoments232To239.reciprocal234:ℝ)/10^12) +
      (RunOneMoments232To239.count234:ℝ)*(coeffB234:ℝ) = (bound234:ℝ) := by
    norm_num [coeffA234, coeffB234, bound234, RunOneMoments232To239.reciprocal234, RunOneMoments232To239.count234]
  exact (hs.trans hf).trans_eq hb

def selected235 : Fin 532 := 15
def coeffA235 : ℚ := (13950138789/10000000000 : ℚ)
def coeffB235 : ℚ := (18531626452345348140536293973/218585533198609607694400000000000000 : ℚ)
def bound235 : ℚ := (2315608378086226735733032024893339452979/341539895622827512022500000000000000000000 : ℚ)
theorem bin_235 (N top : ℕ) (ht : 235 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 235, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound235:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid21 row_valid21 row_density21
    (by norm_num) (by norm_num at he ⊢; exact he) N top 235 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee21).A = coeffA235 := by rfl
  have hb : (fee21).C + (fee21).D*(235/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB235 := by
    norm_num [fee21,coeffB235]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 235, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA235:ℝ)*(∑ q ∈ primeBin top 235, 1/(q.totient:ℝ)) + (primeBin top 235).card*(coeffB235:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 235) (PrunedLateEndpoints.endpoint 234+1) (PrunedLateEndpoints.endpoint 235+1)
    coeffA235 coeffB235 (by norm_num [coeffA235]) (by norm_num [coeffB235])
    (fun q hq => RunOneLateReweight.old_bin_range top 235 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord235.blocks PrunedLateWord235.adjacent_checked PrunedLateWord235.blocks_checked
    RunOneMoments232To239.reciprocal235 RunOneMoments232To239.count235 RunOneMoments232To239.reciprocal235_checked RunOneMoments232To239.count235_checked
  have hb : (coeffA235:ℝ)*((RunOneMoments232To239.reciprocal235:ℝ)/10^12) +
      (RunOneMoments232To239.count235:ℝ)*(coeffB235:ℝ) = (bound235:ℝ) := by
    norm_num [coeffA235, coeffB235, bound235, RunOneMoments232To239.reciprocal235, RunOneMoments232To239.count235]
  exact (hs.trans hf).trans_eq hb

def selected236 : Fin 532 := 15
def coeffA236 : ℚ := (13950138789/10000000000 : ℚ)
def coeffB236 : ℚ := (4648434075515027204595903613/54646383299652401923600000000000000 : ℚ)
def bound236 : ℚ := (2321837679658921677427953436162601517071/341539895622827512022500000000000000000000 : ℚ)
theorem bin_236 (N top : ℕ) (ht : 236 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 236, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound236:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid21 row_valid21 row_density21
    (by norm_num) (by norm_num at he ⊢; exact he) N top 236 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee21).A = coeffA236 := by rfl
  have hb : (fee21).C + (fee21).D*(236/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB236 := by
    norm_num [fee21,coeffB236]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 236, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA236:ℝ)*(∑ q ∈ primeBin top 236, 1/(q.totient:ℝ)) + (primeBin top 236).card*(coeffB236:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 236) (PrunedLateEndpoints.endpoint 235+1) (PrunedLateEndpoints.endpoint 236+1)
    coeffA236 coeffB236 (by norm_num [coeffA236]) (by norm_num [coeffB236])
    (fun q hq => RunOneLateReweight.old_bin_range top 236 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord236.blocks PrunedLateWord236.adjacent_checked PrunedLateWord236.blocks_checked
    RunOneMoments232To239.reciprocal236 RunOneMoments232To239.count236 RunOneMoments232To239.reciprocal236_checked RunOneMoments232To239.count236_checked
  have hb : (coeffA236:ℝ)*((RunOneMoments232To239.reciprocal236:ℝ)/10^12) +
      (RunOneMoments232To239.count236:ℝ)*(coeffB236:ℝ) = (bound236:ℝ) := by
    norm_num [coeffA236, coeffB236, bound236, RunOneMoments232To239.reciprocal236, RunOneMoments232To239.count236]
  exact (hs.trans hf).trans_eq hb

def selected237 : Fin 532 := 15
def coeffA237 : ℚ := (13950138789/10000000000 : ℚ)
def coeffB237 : ℚ := (18655846151774869496230934931/218585533198609607694400000000000000 : ℚ)
def bound237 : ℚ := (426488153689801003212103197727065984921/62098162840514093095000000000000000000000 : ℚ)
theorem bin_237 (N top : ℕ) (ht : 237 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 237, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound237:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid21 row_valid21 row_density21
    (by norm_num) (by norm_num at he ⊢; exact he) N top 237 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee21).A = coeffA237 := by rfl
  have hb : (fee21).C + (fee21).D*(237/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB237 := by
    norm_num [fee21,coeffB237]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 237, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA237:ℝ)*(∑ q ∈ primeBin top 237, 1/(q.totient:ℝ)) + (primeBin top 237).card*(coeffB237:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 237) (PrunedLateEndpoints.endpoint 236+1) (PrunedLateEndpoints.endpoint 237+1)
    coeffA237 coeffB237 (by norm_num [coeffA237]) (by norm_num [coeffB237])
    (fun q hq => RunOneLateReweight.old_bin_range top 237 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord237.blocks PrunedLateWord237.adjacent_checked PrunedLateWord237.blocks_checked
    RunOneMoments232To239.reciprocal237 RunOneMoments232To239.count237 RunOneMoments232To239.reciprocal237_checked RunOneMoments232To239.count237_checked
  have hb : (coeffA237:ℝ)*((RunOneMoments232To239.reciprocal237:ℝ)/10^12) +
      (RunOneMoments232To239.count237:ℝ)*(coeffB237:ℝ) = (bound237:ℝ) := by
    norm_num [coeffA237, coeffB237, bound237, RunOneMoments232To239.reciprocal237, RunOneMoments232To239.count237]
  exact (hs.trans hf).trans_eq hb

private def row20 : ChenSections.LowerRowProof.Row := ⟨33/8,18,2,5,1,false,0⟩
private def fee20 : ChenSections.LowerRowProof.FeeBounds := ⟨(14824357403/10000000000 : ℚ),(190613/20000000000000 : ℚ),(144681/50000000000000 : ℚ)⟩
private theorem row_valid20 : Section4Integration.SecondCellSeventeenRows.validBlocks row20 = true := by decide +kernel
private theorem row_density20 : ChenSections.LowerRowProof.blockDensity (Section4Integration.SecondCellSeventeenRows.tailBlock row20.k row20.m) < 1 := by decide +kernel
private theorem fee_checked20 : Section4Integration.RunOneEarlyDirectedBounds.feesCheck (191/4) 23376565894 row20 fee20 = true := by decide +kernel
private theorem fee_valid20 : Section4Integration.RunOneEarlyVerifier.FeesValid (191/4) row20 fee20 :=
  Section4Integration.RunOneEarlyDirectedBounds.fees_sound fee_checked20

def selected238 : Fin 532 := 15
def coeffA238 : ℚ := (14824357403/10000000000 : ℚ)
def coeffB238 : ℚ := (2872937835192092390298898891/54646383299652401923600000000000000 : ℚ)
def bound238 : ℚ := (2342428336166194929237403317780950855797/341539895622827512022500000000000000000000 : ℚ)
theorem bin_238 (N top : ℕ) (ht : 238 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 238, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound238:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid20 row_valid20 row_density20
    (by norm_num) (by norm_num at he ⊢; exact he) N top 238 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee20).A = coeffA238 := by rfl
  have hb : (fee20).C + (fee20).D*(238/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB238 := by
    norm_num [fee20,coeffB238]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 238, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA238:ℝ)*(∑ q ∈ primeBin top 238, 1/(q.totient:ℝ)) + (primeBin top 238).card*(coeffB238:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 238) (PrunedLateEndpoints.endpoint 237+1) (PrunedLateEndpoints.endpoint 238+1)
    coeffA238 coeffB238 (by norm_num [coeffA238]) (by norm_num [coeffB238])
    (fun q hq => RunOneLateReweight.old_bin_range top 238 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord238.blocks PrunedLateWord238.adjacent_checked PrunedLateWord238.blocks_checked
    RunOneMoments232To239.reciprocal238 RunOneMoments232To239.count238 RunOneMoments232To239.reciprocal238_checked RunOneMoments232To239.count238_checked
  have hb : (coeffA238:ℝ)*((RunOneMoments232To239.reciprocal238:ℝ)/10^12) +
      (RunOneMoments232To239.count238:ℝ)*(coeffB238:ℝ) = (bound238:ℝ) := by
    norm_num [coeffA238, coeffB238, bound238, RunOneMoments232To239.reciprocal238, RunOneMoments232To239.count238]
  exact (hs.trans hf).trans_eq hb

def selected239 : Fin 532 := 15
def coeffA239 : ℚ := (14824357403/10000000000 : ℚ)
def coeffB239 : ℚ := (5765641403839627303504568711/109292766599304803847200000000000000 : ℚ)
def bound239 : ℚ := (9346501802333470405832565183843040281017/1366159582491310048090000000000000000000000 : ℚ)
theorem bin_239 (N top : ℕ) (ht : 239 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 239, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound239:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid20 row_valid20 row_density20
    (by norm_num) (by norm_num at he ⊢; exact he) N top 239 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee20).A = coeffA239 := by rfl
  have hb : (fee20).C + (fee20).D*(239/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB239 := by
    norm_num [fee20,coeffB239]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 239, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA239:ℝ)*(∑ q ∈ primeBin top 239, 1/(q.totient:ℝ)) + (primeBin top 239).card*(coeffB239:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 239) (PrunedLateEndpoints.endpoint 238+1) (PrunedLateEndpoints.endpoint 239+1)
    coeffA239 coeffB239 (by norm_num [coeffA239]) (by norm_num [coeffB239])
    (fun q hq => RunOneLateReweight.old_bin_range top 239 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord239.blocks PrunedLateWord239.adjacent_checked PrunedLateWord239.blocks_checked
    RunOneMoments232To239.reciprocal239 RunOneMoments232To239.count239 RunOneMoments232To239.reciprocal239_checked RunOneMoments232To239.count239_checked
  have hb : (coeffA239:ℝ)*((RunOneMoments232To239.reciprocal239:ℝ)/10^12) +
      (RunOneMoments232To239.count239:ℝ)*(coeffB239:ℝ) = (bound239:ℝ) := by
    norm_num [coeffA239, coeffB239, bound239, RunOneMoments232To239.reciprocal239, RunOneMoments232To239.count239]
  exact (hs.trans hf).trans_eq hb

def selected240 : Fin 532 := 2
def coeffA240 : ℚ := (14824357403/10000000000 : ℚ)
def coeffB240 : ℚ := (144635178432376745660283491/2732319164982620096180000000000000 : ℚ)
def bound240 : ℚ := (9483303842716664995219943281325920302367/1366159582491310048090000000000000000000000 : ℚ)
theorem bin_240 (N top : ℕ) (ht : 240 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 240, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound240:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid20 row_valid20 row_density20
    (by norm_num) (by norm_num at he ⊢; exact he) N top 240 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee20).A = coeffA240 := by rfl
  have hb : (fee20).C + (fee20).D*(240/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB240 := by
    norm_num [fee20,coeffB240]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 240, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA240:ℝ)*(∑ q ∈ primeBin top 240, 1/(q.totient:ℝ)) + (primeBin top 240).card*(coeffB240:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 240) (PrunedLateEndpoints.endpoint 239+1) (PrunedLateEndpoints.endpoint 240+1)
    coeffA240 coeffB240 (by norm_num [coeffA240]) (by norm_num [coeffB240])
    (fun q hq => RunOneLateReweight.old_bin_range top 240 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord240.blocks PrunedLateWord240.adjacent_checked PrunedLateWord240.blocks_checked
    RunOneMoments240To247.reciprocal240 RunOneMoments240To247.count240 RunOneMoments240To247.reciprocal240_checked RunOneMoments240To247.count240_checked
  have hb : (coeffA240:ℝ)*((RunOneMoments240To247.reciprocal240:ℝ)/10^12) +
      (RunOneMoments240To247.count240:ℝ)*(coeffB240:ℝ) = (bound240:ℝ) := by
    norm_num [coeffA240, coeffB240, bound240, RunOneMoments240To247.reciprocal240, RunOneMoments240To247.count240]
  exact (hs.trans hf).trans_eq hb

def selected241 : Fin 532 := 2
def coeffA241 : ℚ := (14824357403/10000000000 : ℚ)
def coeffB241 : ℚ := (5805172870750512349318110569/109292766599304803847200000000000000 : ℚ)
def bound241 : ℚ := (4703615086785246661760330196956626472841/683079791245655024045000000000000000000000 : ℚ)
theorem bin_241 (N top : ℕ) (ht : 241 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 241, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound241:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid20 row_valid20 row_density20
    (by norm_num) (by norm_num at he ⊢; exact he) N top 241 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee20).A = coeffA241 := by rfl
  have hb : (fee20).C + (fee20).D*(241/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB241 := by
    norm_num [fee20,coeffB241]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 241, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA241:ℝ)*(∑ q ∈ primeBin top 241, 1/(q.totient:ℝ)) + (primeBin top 241).card*(coeffB241:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 241) (PrunedLateEndpoints.endpoint 240+1) (PrunedLateEndpoints.endpoint 241+1)
    coeffA241 coeffB241 (by norm_num [coeffA241]) (by norm_num [coeffB241])
    (fun q hq => RunOneLateReweight.old_bin_range top 241 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord241.blocks PrunedLateWord241.adjacent_checked PrunedLateWord241.blocks_checked
    RunOneMoments240To247.reciprocal241 RunOneMoments240To247.count241 RunOneMoments240To247.reciprocal241_checked RunOneMoments240To247.count241_checked
  have hb : (coeffA241:ℝ)*((RunOneMoments240To247.reciprocal241:ℝ)/10^12) +
      (RunOneMoments240To247.count241:ℝ)*(coeffB241:ℝ) = (bound241:ℝ) := by
    norm_num [coeffA241, coeffB241, bound241, RunOneMoments240To247.reciprocal241, RunOneMoments240To247.count241]
  exact (hs.trans hf).trans_eq hb

def selected242 : Fin 532 := 2
def coeffA242 : ℚ := (14824357403/10000000000 : ℚ)
def coeffB242 : ℚ := (2912469302102977436112440749/54646383299652401923600000000000000 : ℚ)
def bound242 : ℚ := (9456600589701693054497490615158650383791/1366159582491310048090000000000000000000000 : ℚ)
theorem bin_242 (N top : ℕ) (ht : 242 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 242, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound242:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid20 row_valid20 row_density20
    (by norm_num) (by norm_num at he ⊢; exact he) N top 242 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee20).A = coeffA242 := by rfl
  have hb : (fee20).C + (fee20).D*(242/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB242 := by
    norm_num [fee20,coeffB242]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 242, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA242:ℝ)*(∑ q ∈ primeBin top 242, 1/(q.totient:ℝ)) + (primeBin top 242).card*(coeffB242:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 242) (PrunedLateEndpoints.endpoint 241+1) (PrunedLateEndpoints.endpoint 242+1)
    coeffA242 coeffB242 (by norm_num [coeffA242]) (by norm_num [coeffB242])
    (fun q hq => RunOneLateReweight.old_bin_range top 242 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord242.blocks PrunedLateWord242.adjacent_checked PrunedLateWord242.blocks_checked
    RunOneMoments240To247.reciprocal242 RunOneMoments240To247.count242 RunOneMoments240To247.reciprocal242_checked RunOneMoments240To247.count242_checked
  have hb : (coeffA242:ℝ)*((RunOneMoments240To247.reciprocal242:ℝ)/10^12) +
      (RunOneMoments240To247.count242:ℝ)*(coeffB242:ℝ) = (bound242:ℝ) := by
    norm_num [coeffA242, coeffB242, bound242, RunOneMoments240To247.reciprocal242, RunOneMoments240To247.count242]
  exact (hs.trans hf).trans_eq hb

private def row4 : ChenSections.LowerRowProof.Row := ⟨33/8,18,1,5,1,false,0⟩
private def fee4 : ChenSections.LowerRowProof.FeeBounds := ⟨(3775827589/2500000000 : ℚ),(142643/20000000000000 : ℚ),(63967/25000000000000 : ℚ)⟩
private theorem row_valid4 : Section4Integration.SecondCellSeventeenRows.validBlocks row4 = true := by decide +kernel
private theorem row_density4 : ChenSections.LowerRowProof.blockDensity (Section4Integration.SecondCellSeventeenRows.tailBlock row4.k row4.m) < 1 := by decide +kernel
private theorem fee_checked4 : Section4Integration.RunOneEarlyDirectedBounds.feesCheck (191/4) 23376565894 row4 fee4 = true := by decide +kernel
private theorem fee_valid4 : Section4Integration.RunOneEarlyVerifier.FeesValid (191/4) row4 fee4 :=
  Section4Integration.RunOneEarlyDirectedBounds.fees_sound fee_checked4

def selected243 : Fin 532 := 2
def coeffA243 : ℚ := (3775827589/2500000000 : ℚ)
def coeffB243 : ℚ := (2513302062971501483641408369/54646383299652401923600000000000000 : ℚ)
def bound243 : ℚ := (108019522151462236112297293327028208341/15524540710128523273750000000000000000000 : ℚ)
theorem bin_243 (N top : ℕ) (ht : 243 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 243, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound243:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid4 row_valid4 row_density4
    (by norm_num) (by norm_num at he ⊢; exact he) N top 243 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee4).A = coeffA243 := by rfl
  have hb : (fee4).C + (fee4).D*(243/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB243 := by
    norm_num [fee4,coeffB243]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 243, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA243:ℝ)*(∑ q ∈ primeBin top 243, 1/(q.totient:ℝ)) + (primeBin top 243).card*(coeffB243:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 243) (PrunedLateEndpoints.endpoint 242+1) (PrunedLateEndpoints.endpoint 243+1)
    coeffA243 coeffB243 (by norm_num [coeffA243]) (by norm_num [coeffB243])
    (fun q hq => RunOneLateReweight.old_bin_range top 243 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord243.blocks PrunedLateWord243.adjacent_checked PrunedLateWord243.blocks_checked
    RunOneMoments240To247.reciprocal243 RunOneMoments240To247.count243 RunOneMoments240To247.reciprocal243_checked RunOneMoments240To247.count243_checked
  have hb : (coeffA243:ℝ)*((RunOneMoments240To247.reciprocal243:ℝ)/10^12) +
      (RunOneMoments240To247.count243:ℝ)*(coeffB243:ℝ) = (bound243:ℝ) := by
    norm_num [coeffA243, coeffB243, bound243, RunOneMoments240To247.reciprocal243, RunOneMoments240To247.count243]
  exact (hs.trans hf).trans_eq hb

def selected244 : Fin 532 := 2
def coeffA244 : ℚ := (3775827589/2500000000 : ℚ)
def coeffB244 : ℚ := (315255121996602955828253209/6830797912456550240450000000000000 : ℚ)
def bound244 : ℚ := (475967227352028267768710118291012966859/68307979124565502404500000000000000000000 : ℚ)
theorem bin_244 (N top : ℕ) (ht : 244 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 244, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound244:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid4 row_valid4 row_density4
    (by norm_num) (by norm_num at he ⊢; exact he) N top 244 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee4).A = coeffA244 := by rfl
  have hb : (fee4).C + (fee4).D*(244/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB244 := by
    norm_num [fee4,coeffB244]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 244, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA244:ℝ)*(∑ q ∈ primeBin top 244, 1/(q.totient:ℝ)) + (primeBin top 244).card*(coeffB244:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 244) (PrunedLateEndpoints.endpoint 243+1) (PrunedLateEndpoints.endpoint 244+1)
    coeffA244 coeffB244 (by norm_num [coeffA244]) (by norm_num [coeffB244])
    (fun q hq => RunOneLateReweight.old_bin_range top 244 (by norm_num) (by norm_num) ht hq)
    PrunedLateWordData.divisors PrunedLateWord244.blocks PrunedLateWord244.adjacent_checked PrunedLateWord244.blocks_checked
    RunOneMoments240To247.reciprocal244 RunOneMoments240To247.count244 RunOneMoments240To247.reciprocal244_checked RunOneMoments240To247.count244_checked
  have hb : (coeffA244:ℝ)*((RunOneMoments240To247.reciprocal244:ℝ)/10^12) +
      (RunOneMoments240To247.count244:ℝ)*(coeffB244:ℝ) = (bound244:ℝ) := by
    norm_num [coeffA244, coeffB244, bound244, RunOneMoments240To247.reciprocal244, RunOneMoments240To247.count244]
  exact (hs.trans hf).trans_eq hb

def selected245 : Fin 532 := 2
def coeffA245 : ℚ := (3775827589/2500000000 : ℚ)
def coeffB245 : ℚ := (101231195558965832384425719/2185855331986096076944000000000000 : ℚ)
def bound245 : ℚ := (2388373945304471363976938750521270541961/341539895622827512022500000000000000000000 : ℚ)
theorem bin_245 (N top : ℕ) (ht : 245 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 245, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound245:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid4 row_valid4 row_density4
    (by norm_num) (by norm_num at he ⊢; exact he) N top 245 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee4).A = coeffA245 := by rfl
  have hb : (fee4).C + (fee4).D*(245/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB245 := by
    norm_num [fee4,coeffB245]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 245, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA245:ℝ)*(∑ q ∈ primeBin top 245, 1/(q.totient:ℝ)) + (primeBin top 245).card*(coeffB245:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 245) 4197502 4468217
    coeffA245 coeffB245 (by norm_num [coeffA245]) (by norm_num [coeffB245])
    (fun q hq => RunOneLateWord245.bin_range top ht hq)
    RunOneLateWord245.divisors RunOneLateWord245.blocks RunOneLateWord245.adjacent_checked RunOneLateWord245.blocks_checked
    RunOneMoments240To247.reciprocal245 RunOneMoments240To247.count245 RunOneMoments240To247.reciprocal245_checked RunOneMoments240To247.count245_checked
  have hb : (coeffA245:ℝ)*((RunOneMoments240To247.reciprocal245:ℝ)/10^12) +
      (RunOneMoments240To247.count245:ℝ)*(coeffB245:ℝ) = (bound245:ℝ) := by
    norm_num [coeffA245, coeffB245, bound245, RunOneMoments240To247.reciprocal245, RunOneMoments240To247.count245]
  exact (hs.trans hf).trans_eq hb

def selected246 : Fin 532 := 2
def coeffA246 : ℚ := (3775827589/2500000000 : ℚ)
def coeffB246 : ℚ := (1269759400987733986297630139/27323191649826200961800000000000000 : ℚ)
def bound246 : ℚ := (479294112042275602926096710193257288897/68307979124565502404500000000000000000000 : ℚ)
theorem bin_246 (N top : ℕ) (ht : 246 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 246, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound246:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid4 row_valid4 row_density4
    (by norm_num) (by norm_num at he ⊢; exact he) N top 246 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee4).A = coeffA246 := by rfl
  have hb : (fee4).C + (fee4).D*(246/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB246 := by
    norm_num [fee4,coeffB246]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 246, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA246:ℝ)*(∑ q ∈ primeBin top 246, 1/(q.totient:ℝ)) + (primeBin top 246).card*(coeffB246:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 246) 4468217 4756393
    coeffA246 coeffB246 (by norm_num [coeffA246]) (by norm_num [coeffB246])
    (fun q hq => RunOneLateWord246.bin_range top ht hq)
    RunOneLateWord246.divisors RunOneLateWord246.blocks RunOneLateWord246.adjacent_checked RunOneLateWord246.blocks_checked
    RunOneMoments240To247.reciprocal246 RunOneMoments240To247.count246 RunOneMoments240To247.reciprocal246_checked RunOneMoments240To247.count246_checked
  have hb : (coeffA246:ℝ)*((RunOneMoments240To247.reciprocal246:ℝ)/10^12) +
      (RunOneMoments240To247.count246:ℝ)*(coeffB246:ℝ) = (bound246:ℝ) := by
    norm_num [coeffA246, coeffB246, bound246, RunOneMoments240To247.reciprocal246, RunOneMoments240To247.count246]
  exact (hs.trans hf).trans_eq hb

def selected247 : Fin 532 := 2
def coeffA247 : ℚ := (3775827589/2500000000 : ℚ)
def coeffB247 : ℚ := (2548257714976790135579877581/54646383299652401923600000000000000 : ℚ)
def bound247 : ℚ := (2481029583292261096800132094568292591/350656977025490258750000000000000000000 : ℚ)
theorem bin_247 (N top : ℕ) (ht : 247 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 247, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound247:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid4 row_valid4 row_density4
    (by norm_num) (by norm_num at he ⊢; exact he) N top 247 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee4).A = coeffA247 := by rfl
  have hb : (fee4).C + (fee4).D*(247/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB247 := by
    norm_num [fee4,coeffB247]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 247, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA247:ℝ)*(∑ q ∈ primeBin top 247, 1/(q.totient:ℝ)) + (primeBin top 247).card*(coeffB247:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 247) 4756393 5063154
    coeffA247 coeffB247 (by norm_num [coeffA247]) (by norm_num [coeffB247])
    (fun q hq => RunOneLateWord247.bin_range top ht hq)
    RunOneLateWord247.divisors RunOneLateWord247.blocks RunOneLateWord247.adjacent_checked RunOneLateWord247.blocks_checked
    RunOneMoments240To247.reciprocal247 RunOneMoments240To247.count247 RunOneMoments240To247.reciprocal247_checked RunOneMoments240To247.count247_checked
  have hb : (coeffA247:ℝ)*((RunOneMoments240To247.reciprocal247:ℝ)/10^12) +
      (RunOneMoments240To247.count247:ℝ)*(coeffB247:ℝ) = (bound247:ℝ) := by
    norm_num [coeffA247, coeffB247, bound247, RunOneMoments240To247.reciprocal247, RunOneMoments240To247.count247]
  exact (hs.trans hf).trans_eq hb

def selected248 : Fin 532 := 2
def coeffA248 : ℚ := (3775827589/2500000000 : ℚ)
def coeffB248 : ℚ := (639249156994528074641123721/13661595824913100480900000000000000 : ℚ)
def bound248 : ℚ := (1211215638789566441021450475688176137177/170769947811413756011250000000000000000000 : ℚ)
theorem bin_248 (N top : ℕ) (ht : 248 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 248, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound248:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid4 row_valid4 row_density4
    (by norm_num) (by norm_num at he ⊢; exact he) N top 248 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee4).A = coeffA248 := by rfl
  have hb : (fee4).C + (fee4).D*(248/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB248 := by
    norm_num [fee4,coeffB248]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 248, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA248:ℝ)*(∑ q ∈ primeBin top 248, 1/(q.totient:ℝ)) + (primeBin top 248).card*(coeffB248:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 248) 5063154 5389699
    coeffA248 coeffB248 (by norm_num [coeffA248]) (by norm_num [coeffB248])
    (fun q hq => RunOneLateWord248.bin_range top ht hq)
    RunOneLateWord248.divisors RunOneLateWord248.blocks RunOneLateWord248.adjacent_checked RunOneLateWord248.blocks_checked
    RunOneMoments248To249.reciprocal248 RunOneMoments248To249.count248 RunOneMoments248To249.reciprocal248_checked RunOneMoments248To249.count248_checked
  have hb : (coeffA248:ℝ)*((RunOneMoments248To249.reciprocal248:ℝ)/10^12) +
      (RunOneMoments248To249.count248:ℝ)*(coeffB248:ℝ) = (bound248:ℝ) := by
    norm_num [coeffA248, coeffB248, bound248, RunOneMoments248To249.reciprocal248, RunOneMoments248To249.count248]
  exact (hs.trans hf).trans_eq hb

def selected249 : Fin 532 := 2
def coeffA249 : ℚ := (3775827589/2500000000 : ℚ)
def coeffB249 : ℚ := (2565735540979434461549112187/54646383299652401923600000000000000 : ℚ)
def bound249 : ℚ := (2424488266153351041826951571904782547829/341539895622827512022500000000000000000000 : ℚ)
theorem bin_249 (N top : ℕ) (ht : 249 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 249, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound249:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid4 row_valid4 row_density4
    (by norm_num) (by norm_num at he ⊢; exact he) N top 249 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee4).A = coeffA249 := by rfl
  have hb : (fee4).C + (fee4).D*(249/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB249 := by
    norm_num [fee4,coeffB249]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 249, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA249:ℝ)*(∑ q ∈ primeBin top 249, 1/(q.totient:ℝ)) + (primeBin top 249).card*(coeffB249:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 249) 5389699 5737305
    coeffA249 coeffB249 (by norm_num [coeffA249]) (by norm_num [coeffB249])
    (fun q hq => RunOneLateWord249.bin_range top ht hq)
    RunOneLateWord249.divisors RunOneLateWord249.blocks RunOneLateWord249.adjacent_checked RunOneLateWord249.blocks_checked
    RunOneMoments248To249.reciprocal249 RunOneMoments248To249.count249 RunOneMoments248To249.reciprocal249_checked RunOneMoments248To249.count249_checked
  have hb : (coeffA249:ℝ)*((RunOneMoments248To249.reciprocal249:ℝ)/10^12) +
      (RunOneMoments248To249.count249:ℝ)*(coeffB249:ℝ) = (bound249:ℝ) := by
    norm_num [coeffA249, coeffB249, bound249, RunOneMoments248To249.reciprocal249, RunOneMoments248To249.count249]
  exact (hs.trans hf).trans_eq hb

def selected250 : Fin 532 := 2
def coeffA250 : ℚ := (3775827589/2500000000 : ℚ)
def coeffB250 : ℚ := (257447445398075662453372949/5464638329965240192360000000000000 : ℚ)
def bound250 : ℚ := (2449030946008402883952618838376376846763/341539895622827512022500000000000000000000 : ℚ)
theorem bin_250 (N top : ℕ) (ht : 250 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 250, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound250:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid4 row_valid4 row_density4
    (by norm_num) (by norm_num at he ⊢; exact he) N top 250 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee4).A = coeffA250 := by rfl
  have hb : (fee4).C + (fee4).D*(250/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB250 := by
    norm_num [fee4,coeffB250]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 250, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA250:ℝ)*(∑ q ∈ primeBin top 250, 1/(q.totient:ℝ)) + (primeBin top 250).card*(coeffB250:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 250) 5737305 6107329
    coeffA250 coeffB250 (by norm_num [coeffA250]) (by norm_num [coeffB250])
    (fun q hq => RunOneLateWord250.bin_range top ht hq)
    RunOneLateWord250.divisors RunOneLateWord250.blocks RunOneLateWord250.adjacent_checked RunOneLateWord250.blocks_checked
    RunOneMoments250To251.reciprocal250 RunOneMoments250To251.count250 RunOneMoments250To251.reciprocal250_checked RunOneMoments250To251.count250_checked
  have hb : (coeffA250:ℝ)*((RunOneMoments250To251.reciprocal250:ℝ)/10^12) +
      (RunOneMoments250To251.count250:ℝ)*(coeffB250:ℝ) = (bound250:ℝ) := by
    norm_num [coeffA250, coeffB250, bound250, RunOneMoments250To251.reciprocal250, RunOneMoments250To251.count250]
  exact (hs.trans hf).trans_eq hb

private def row3 : ChenSections.LowerRowProof.Row := ⟨33/8,18,1,4,1,false,0⟩
private def fee3 : ChenSections.LowerRowProof.FeeBounds := ⟨(16258972599/10000000000 : ℚ),(68453/20000000000000 : ℚ),(80767/50000000000000 : ℚ)⟩
private theorem row_valid3 : Section4Integration.SecondCellSeventeenRows.validBlocks row3 = true := by decide +kernel
private theorem row_density3 : ChenSections.LowerRowProof.blockDensity (Section4Integration.SecondCellSeventeenRows.tailBlock row3.k row3.m) < 1 := by decide +kernel
private theorem fee_checked3 : Section4Integration.RunOneEarlyDirectedBounds.feesCheck (191/4) 23376565894 row3 fee3 = true := by decide +kernel
private theorem fee_valid3 : Section4Integration.RunOneEarlyVerifier.FeesValid (191/4) row3 fee3 :=
  Section4Integration.RunOneEarlyDirectedBounds.fees_sound fee_checked3

def selected251 : Fin 532 := 1
def coeffA251 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB251 : ℚ := (3143620225677109117105153333/109292766599304803847200000000000000 : ℚ)
def bound251 : ℚ := (2460600915135460352752690729507117739543/341539895622827512022500000000000000000000 : ℚ)
theorem bin_251 (N top : ℕ) (ht : 251 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 251, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound251:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 251 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA251 := by rfl
  have hb : (fee3).C + (fee3).D*(251/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB251 := by
    norm_num [fee3,coeffB251]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 251, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA251:ℝ)*(∑ q ∈ primeBin top 251, 1/(q.totient:ℝ)) + (primeBin top 251).card*(coeffB251:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 251) 6107329 6501218
    coeffA251 coeffB251 (by norm_num [coeffA251]) (by norm_num [coeffB251])
    (fun q hq => RunOneLateWord251.bin_range top ht hq)
    RunOneLateWord251.divisors RunOneLateWord251.blocks RunOneLateWord251.adjacent_checked RunOneLateWord251.blocks_checked
    RunOneMoments250To251.reciprocal251 RunOneMoments250To251.count251 RunOneMoments250To251.reciprocal251_checked RunOneMoments250To251.count251_checked
  have hb : (coeffA251:ℝ)*((RunOneMoments250To251.reciprocal251:ℝ)/10^12) +
      (RunOneMoments250To251.count251:ℝ)*(coeffB251:ℝ) = (bound251:ℝ) := by
    norm_num [coeffA251, coeffB251, bound251, RunOneMoments250To251.reciprocal251, RunOneMoments250To251.count251]
  exact (hs.trans hf).trans_eq hb

def selected252 : Fin 532 := 1
def coeffA252 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB252 : ℚ := (788663571694254170242640459/27323191649826200961800000000000000 : ℚ)
def bound252 : ℚ := (225281142672694334673135611396715545123/31049081420257046547500000000000000000000 : ℚ)
theorem bin_252 (N top : ℕ) (ht : 252 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 252, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound252:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 252 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA252 := by rfl
  have hb : (fee3).C + (fee3).D*(252/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB252 := by
    norm_num [fee3,coeffB252]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 252, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA252:ℝ)*(∑ q ∈ primeBin top 252, 1/(q.totient:ℝ)) + (primeBin top 252).card*(coeffB252:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 252) 6501218 6920510
    coeffA252 coeffB252 (by norm_num [coeffA252]) (by norm_num [coeffB252])
    (fun q hq => RunOneLateWord252.bin_range top ht hq)
    RunOneLateWord252.divisors RunOneLateWord252.blocks RunOneLateWord252.adjacent_checked RunOneLateWord252.blocks_checked
    RunOneMoments252To254.reciprocal252 RunOneMoments252To254.count252 RunOneMoments252To254.reciprocal252_checked RunOneMoments252To254.count252_checked
  have hb : (coeffA252:ℝ)*((RunOneMoments252To254.reciprocal252:ℝ)/10^12) +
      (RunOneMoments252To254.count252:ℝ)*(coeffB252:ℝ) = (bound252:ℝ) := by
    norm_num [coeffA252, coeffB252, bound252, RunOneMoments252To254.reciprocal252, RunOneMoments252To254.count252]
  exact (hs.trans hf).trans_eq hb

def selected253 : Fin 532 := 1
def coeffA253 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB253 : ℚ := (3165688347876924244835970339/109292766599304803847200000000000000 : ℚ)
def bound253 : ℚ := (36058424806967441733987462978822730323/4967853027241127447600000000000000000000 : ℚ)
theorem bin_253 (N top : ℕ) (ht : 253 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 253, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound253:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 253 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA253 := by rfl
  have hb : (fee3).C + (fee3).D*(253/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB253 := by
    norm_num [fee3,coeffB253]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 253, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA253:ℝ)*(∑ q ∈ primeBin top 253, 1/(q.totient:ℝ)) + (primeBin top 253).card*(coeffB253:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 253) 6920510 7366845
    coeffA253 coeffB253 (by norm_num [coeffA253]) (by norm_num [coeffB253])
    (fun q hq => RunOneLateWord253.bin_range top ht hq)
    RunOneLateWord253.divisors RunOneLateWord253.blocks RunOneLateWord253.adjacent_checked RunOneLateWord253.blocks_checked
    RunOneMoments252To254.reciprocal253 RunOneMoments252To254.count253 RunOneMoments252To254.reciprocal253_checked RunOneMoments252To254.count253_checked
  have hb : (coeffA253:ℝ)*((RunOneMoments252To254.reciprocal253:ℝ)/10^12) +
      (RunOneMoments252To254.count253:ℝ)*(coeffB253:ℝ) = (bound253:ℝ) := by
    norm_num [coeffA253, coeffB253, bound253, RunOneMoments252To254.reciprocal253, RunOneMoments252To254.count253]
  exact (hs.trans hf).trans_eq hb

def selected254 : Fin 532 := 1
def coeffA254 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB254 : ℚ := (1588361204488415904350689421/54646383299652401923600000000000000 : ℚ)
def bound254 : ℚ := (9935359105687579432726546565380033634517/1366159582491310048090000000000000000000000 : ℚ)
theorem bin_254 (N top : ℕ) (ht : 254 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 254, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound254:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 254 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA254 := by rfl
  have hb : (fee3).C + (fee3).D*(254/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB254 := by
    norm_num [fee3,coeffB254]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 254, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA254:ℝ)*(∑ q ∈ primeBin top 254, 1/(q.totient:ℝ)) + (primeBin top 254).card*(coeffB254:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 254) 7366845 7841966
    coeffA254 coeffB254 (by norm_num [coeffA254]) (by norm_num [coeffB254])
    (fun q hq => RunOneLateWord254.bin_range top ht hq)
    RunOneLateWord254.divisors RunOneLateWord254.blocks RunOneLateWord254.adjacent_checked RunOneLateWord254.blocks_checked
    RunOneMoments252To254.reciprocal254 RunOneMoments252To254.count254 RunOneMoments252To254.reciprocal254_checked RunOneMoments252To254.count254_checked
  have hb : (coeffA254:ℝ)*((RunOneMoments252To254.reciprocal254:ℝ)/10^12) +
      (RunOneMoments252To254.count254:ℝ)*(coeffB254:ℝ) = (bound254:ℝ) := by
    norm_num [coeffA254, coeffB254, bound254, RunOneMoments252To254.reciprocal254, RunOneMoments252To254.count254]
  exact (hs.trans hf).trans_eq hb

def selected255 : Fin 532 := 1
def coeffA255 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB255 : ℚ := (637551294015347874513357469/21858553319860960769440000000000000 : ℚ)
def bound255 : ℚ := (4999028393476581517792646866758325863771/683079791245655024045000000000000000000000 : ℚ)
theorem bin_255 (N top : ℕ) (ht : 255 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 255, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound255:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 255 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA255 := by rfl
  have hb : (fee3).C + (fee3).D*(255/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB255 := by
    norm_num [fee3,coeffB255]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 255, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA255:ℝ)*(∑ q ∈ primeBin top 255, 1/(q.totient:ℝ)) + (primeBin top 255).card*(coeffB255:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 255) 7841966 8347729
    coeffA255 coeffB255 (by norm_num [coeffA255]) (by norm_num [coeffB255])
    (fun q hq => RunTwoLateWord255.bin_range top ht hq)
    RunTwoLateWord255.divisors RunTwoLateWord255.blocks RunTwoLateWord255.adjacent_checked RunTwoLateWord255.blocks_checked
    RunTwoMoments255.reciprocal255 RunTwoMoments255.count255 RunTwoMoments255.reciprocal255_checked RunTwoMoments255.count255_checked
  have hb : (coeffA255:ℝ)*((RunTwoMoments255.reciprocal255:ℝ)/10^12) +
      (RunTwoMoments255.count255:ℝ)*(coeffB255:ℝ) = (bound255:ℝ) := by
    norm_num [coeffA255, coeffB255, bound255, RunTwoMoments255.reciprocal255, RunTwoMoments255.count255]
  exact (hs.trans hf).trans_eq hb

def selected256 : Fin 532 := 1
def coeffA256 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB256 : ℚ := (399848816397080867054024481/13661595824913100480900000000000000 : ℚ)
def bound256 : ℚ := (57075892710309785886203538055933773417/7762270355064261636875000000000000000000 : ℚ)
theorem bin_256 (N top : ℕ) (ht : 256 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 256, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound256:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 256 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA256 := by rfl
  have hb : (fee3).C + (fee3).D*(256/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB256 := by
    norm_num [fee3,coeffB256]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 256, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA256:ℝ)*(∑ q ∈ primeBin top 256, 1/(q.totient:ℝ)) + (primeBin top 256).card*(coeffB256:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 256) 8347729 8886111
    coeffA256 coeffB256 (by norm_num [coeffA256]) (by norm_num [coeffB256])
    (fun q hq => RunTwoLateWord256.bin_range top ht hq)
    RunTwoLateWord256.divisors RunTwoLateWord256.blocks RunTwoLateWord256.adjacent_checked RunTwoLateWord256.blocks_checked
    RunTwoMoments256258.reciprocal256 RunTwoMoments256258.count256 RunTwoMoments256258.reciprocal256_checked RunTwoMoments256258.count256_checked
  have hb : (coeffA256:ℝ)*((RunTwoMoments256258.reciprocal256:ℝ)/10^12) +
      (RunTwoMoments256258.count256:ℝ)*(coeffB256:ℝ) = (bound256:ℝ) := by
    norm_num [coeffA256, coeffB256, bound256, RunTwoMoments256258.reciprocal256, RunTwoMoments256258.count256]
  exact (hs.trans hf).trans_eq hb

def selected257 : Fin 532 := 1
def coeffA257 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB257 : ℚ := (3209824592276554500297604351/109292766599304803847200000000000000 : ℚ)
def bound257 : ℚ := (1008065879503273032222173232635474700891/136615958249131004809000000000000000000000 : ℚ)
theorem bin_257 (N top : ℕ) (ht : 257 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 257, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound257:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 257 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA257 := by rfl
  have hb : (fee3).C + (fee3).D*(257/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB257 := by
    norm_num [fee3,coeffB257]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 257, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA257:ℝ)*(∑ q ∈ primeBin top 257, 1/(q.totient:ℝ)) + (primeBin top 257).card*(coeffB257:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 257) 8886111 9459216
    coeffA257 coeffB257 (by norm_num [coeffA257]) (by norm_num [coeffB257])
    (fun q hq => RunTwoLateWord257.bin_range top ht hq)
    RunTwoLateWord257.divisors RunTwoLateWord257.blocks RunTwoLateWord257.adjacent_checked RunTwoLateWord257.blocks_checked
    RunTwoMoments256258.reciprocal257 RunTwoMoments256258.count257 RunTwoMoments256258.reciprocal257_checked RunTwoMoments256258.count257_checked
  have hb : (coeffA257:ℝ)*((RunTwoMoments256258.reciprocal257:ℝ)/10^12) +
      (RunTwoMoments256258.count257:ℝ)*(coeffB257:ℝ) = (bound257:ℝ) := by
    norm_num [coeffA257, coeffB257, bound257, RunTwoMoments256258.reciprocal257, RunTwoMoments256258.count257]
  exact (hs.trans hf).trans_eq hb

def selected258 : Fin 532 := 1
def coeffA258 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB258 : ℚ := (1610429326688231032081506427/54646383299652401923600000000000000 : ℚ)
def bound258 : ℚ := (633822162149417421620185710000817857831/85384973905706878005625000000000000000000 : ℚ)
theorem bin_258 (N top : ℕ) (ht : 258 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 258, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound258:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 258 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA258 := by rfl
  have hb : (fee3).C + (fee3).D*(258/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB258 := by
    norm_num [fee3,coeffB258]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 258, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA258:ℝ)*(∑ q ∈ primeBin top 258, 1/(q.totient:ℝ)) + (primeBin top 258).card*(coeffB258:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 258) 9459216 10069283
    coeffA258 coeffB258 (by norm_num [coeffA258]) (by norm_num [coeffB258])
    (fun q hq => RunTwoLateWord258.bin_range top ht hq)
    RunTwoLateWord258.divisors RunTwoLateWord258.blocks RunTwoLateWord258.adjacent_checked RunTwoLateWord258.blocks_checked
    RunTwoMoments256258.reciprocal258 RunTwoMoments256258.count258 RunTwoMoments256258.reciprocal258_checked RunTwoMoments256258.count258_checked
  have hb : (coeffA258:ℝ)*((RunTwoMoments256258.reciprocal258:ℝ)/10^12) +
      (RunTwoMoments256258.count258:ℝ)*(coeffB258:ℝ) = (bound258:ℝ) := by
    norm_num [coeffA258, coeffB258, bound258, RunTwoMoments256258.reciprocal258, RunTwoMoments256258.count258]
  exact (hs.trans hf).trans_eq hb

def selected259 : Fin 532 := 1
def coeffA259 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB259 : ℚ := (3231892714476369628028421357/109292766599304803847200000000000000 : ℚ)
def bound259 : ℚ := (10242221208128943929334296420168473293579/1366159582491310048090000000000000000000000 : ℚ)
theorem bin_259 (N top : ℕ) (ht : 259 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 259, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound259:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 259 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA259 := by rfl
  have hb : (fee3).C + (fee3).D*(259/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB259 := by
    norm_num [fee3,coeffB259]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 259, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA259:ℝ)*(∑ q ∈ primeBin top 259, 1/(q.totient:ℝ)) + (primeBin top 259).card*(coeffB259:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 259) 10069283 10718696
    coeffA259 coeffB259 (by norm_num [coeffA259]) (by norm_num [coeffB259])
    (fun q hq => RunTwoLateWord259.bin_range top ht hq)
    RunTwoLateWord259.divisors RunTwoLateWord259.blocks RunTwoLateWord259.adjacent_checked RunTwoLateWord259.blocks_checked
    RunTwoMoments259.reciprocal259 RunTwoMoments259.count259 RunTwoMoments259.reciprocal259_checked RunTwoMoments259.count259_checked
  have hb : (coeffA259:ℝ)*((RunTwoMoments259.reciprocal259:ℝ)/10^12) +
      (RunTwoMoments259.count259:ℝ)*(coeffB259:ℝ) = (bound259:ℝ) := by
    norm_num [coeffA259, coeffB259, bound259, RunTwoMoments259.reciprocal259, RunTwoMoments259.count259]
  exact (hs.trans hf).trans_eq hb

def selected260 : Fin 532 := 1
def coeffA260 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB260 : ℚ := (162146338778813859594691493/5464638329965240192360000000000000 : ℚ)
def bound260 : ℚ := (10267949012685477452401561582039112405611/1366159582491310048090000000000000000000000 : ℚ)
theorem bin_260 (N top : ℕ) (ht : 260 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 260, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound260:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 260 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA260 := by rfl
  have hb : (fee3).C + (fee3).D*(260/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB260 := by
    norm_num [fee3,coeffB260]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 260, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA260:ℝ)*(∑ q ∈ primeBin top 260, 1/(q.totient:ℝ)) + (primeBin top 260).card*(coeffB260:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 260) 10718696 11409992
    coeffA260 coeffB260 (by norm_num [coeffA260]) (by norm_num [coeffB260])
    (fun q hq => RunTwoLateWord260.bin_range top ht hq)
    RunTwoLateWord260.divisors RunTwoLateWord260.blocks RunTwoLateWord260.adjacent_checked RunTwoLateWord260.blocks_checked
    RunTwoMoments260261.reciprocal260 RunTwoMoments260261.count260 RunTwoMoments260261.reciprocal260_checked RunTwoMoments260261.count260_checked
  have hb : (coeffA260:ℝ)*((RunTwoMoments260261.reciprocal260:ℝ)/10^12) +
      (RunTwoMoments260261.count260:ℝ)*(coeffB260:ℝ) = (bound260:ℝ) := by
    norm_num [coeffA260, coeffB260, bound260, RunTwoMoments260261.reciprocal260, RunTwoMoments260261.count260]
  exact (hs.trans hf).trans_eq hb

def selected261 : Fin 532 := 1
def coeffA261 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB261 : ℚ := (3253960836676184755759238363/109292766599304803847200000000000000 : ℚ)
def bound261 : ℚ := (2075819608777814572467581354238083374477/273231916498262009618000000000000000000000 : ℚ)
theorem bin_261 (N top : ℕ) (ht : 261 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 261, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound261:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 261 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA261 := by rfl
  have hb : (fee3).C + (fee3).D*(261/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB261 := by
    norm_num [fee3,coeffB261]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 261, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA261:ℝ)*(∑ q ∈ primeBin top 261, 1/(q.totient:ℝ)) + (primeBin top 261).card*(coeffB261:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 261) 11409992 12145874
    coeffA261 coeffB261 (by norm_num [coeffA261]) (by norm_num [coeffB261])
    (fun q hq => RunTwoLateWord261.bin_range top ht hq)
    RunTwoLateWord261.divisors RunTwoLateWord261.blocks RunTwoLateWord261.adjacent_checked RunTwoLateWord261.blocks_checked
    RunTwoMoments260261.reciprocal261 RunTwoMoments260261.count261 RunTwoMoments260261.reciprocal261_checked RunTwoMoments260261.count261_checked
  have hb : (coeffA261:ℝ)*((RunTwoMoments260261.reciprocal261:ℝ)/10^12) +
      (RunTwoMoments260261.count261:ℝ)*(coeffB261:ℝ) = (bound261:ℝ) := by
    norm_num [coeffA261, coeffB261, bound261, RunTwoMoments260261.reciprocal261, RunTwoMoments260261.count261]
  exact (hs.trans hf).trans_eq hb

def selected262 : Fin 532 := 0
def coeffA262 : ℚ := (16258972599/10000000000 : ℚ)
def coeffB262 : ℚ := (1632497448888046159812323433/54646383299652401923600000000000000 : ℚ)
def bound262 : ℚ := (10454510510441637169679911760827935596211/1366159582491310048090000000000000000000000 : ℚ)
theorem bin_262 (N top : ℕ) (ht : 262 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 262, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound262:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid3 row_valid3 row_density3
    (by norm_num) (by norm_num at he ⊢; exact he) N top 262 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee3).A = coeffA262 := by rfl
  have hb : (fee3).C + (fee3).D*(262/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB262 := by
    norm_num [fee3,coeffB262]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 262, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA262:ℝ)*(∑ q ∈ primeBin top 262, 1/(q.totient:ℝ)) + (primeBin top 262).card*(coeffB262:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 262) 12145874 12929215
    coeffA262 coeffB262 (by norm_num [coeffA262]) (by norm_num [coeffB262])
    (fun q hq => RunTwoLateWord262.bin_range top ht hq)
    RunTwoLateWord262.divisors RunTwoLateWord262.blocks RunTwoLateWord262.adjacent_checked RunTwoLateWord262.blocks_checked
    RunTwoMoments262.reciprocal262 RunTwoMoments262.count262 RunTwoMoments262.reciprocal262_checked RunTwoMoments262.count262_checked
  have hb : (coeffA262:ℝ)*((RunTwoMoments262.reciprocal262:ℝ)/10^12) +
      (RunTwoMoments262.count262:ℝ)*(coeffB262:ℝ) = (bound262:ℝ) := by
    norm_num [coeffA262, coeffB262, bound262, RunTwoMoments262.reciprocal262, RunTwoMoments262.count262]
  exact (hs.trans hf).trans_eq hb

private def row2 : ChenSections.LowerRowProof.Row := ⟨33/8,18,1,3,1,false,0⟩
private def fee2 : ChenSections.LowerRowProof.FeeBounds := ⟨(8966345173/5000000000 : ℚ),(9/7812500000 : ℚ),(19079/20000000000000 : ℚ)⟩
private theorem row_valid2 : Section4Integration.SecondCellSeventeenRows.validBlocks row2 = true := by decide +kernel
private theorem row_density2 : ChenSections.LowerRowProof.blockDensity (Section4Integration.SecondCellSeventeenRows.tailBlock row2.k row2.m) < 1 := by decide +kernel
private theorem fee_checked2 : Section4Integration.RunOneEarlyDirectedBounds.feesCheck (191/4) 23376565894 row2 fee2 = true := by decide +kernel
private theorem fee_valid2 : Section4Integration.RunOneEarlyVerifier.FeesValid (191/4) row2 fee2 :=
  Section4Integration.RunOneEarlyDirectedBounds.fees_sound fee_checked2

def selected263 : Fin 532 := 0
def coeffA263 : ℚ := (8966345173/5000000000 : ℚ)
def coeffB263 : ℚ := (735870520784089479530279353/43717106639721921538880000000000000 : ℚ)
def bound263 : ℚ := (5239842868452217999063927530029560919749/683079791245655024045000000000000000000000 : ℚ)
theorem bin_263 (N top : ℕ) (ht : 263 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 263, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound263:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid2 row_valid2 row_density2
    (by norm_num) (by norm_num at he ⊢; exact he) N top 263 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee2).A = coeffA263 := by rfl
  have hb : (fee2).C + (fee2).D*(263/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB263 := by
    norm_num [fee2,coeffB263]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 263, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA263:ℝ)*(∑ q ∈ primeBin top 263, 1/(q.totient:ℝ)) + (primeBin top 263).card*(coeffB263:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 263) 12929215 13763078
    coeffA263 coeffB263 (by norm_num [coeffA263]) (by norm_num [coeffB263])
    (fun q hq => RunTwoLateWord263.bin_range top ht hq)
    RunTwoLateWord263.divisors RunTwoLateWord263.blocks RunTwoLateWord263.adjacent_checked RunTwoLateWord263.blocks_checked
    RunTwoMoments263265.reciprocal263 RunTwoMoments263265.count263 RunTwoMoments263265.reciprocal263_checked RunTwoMoments263265.count263_checked
  have hb : (coeffA263:ℝ)*((RunTwoMoments263265.reciprocal263:ℝ)/10^12) +
      (RunTwoMoments263265.count263:ℝ)*(coeffB263:ℝ) = (bound263:ℝ) := by
    norm_num [coeffA263, coeffB263, bound263, RunTwoMoments263265.reciprocal263, RunTwoMoments263265.count263]
  exact (hs.trans hf).trans_eq hb

def selected264 : Fin 532 := 0
def coeffA264 : ℚ := (8966345173/5000000000 : ℚ)
def coeffB264 : ℚ := (92309627081440581246378783/5464638329965240192360000000000000 : ℚ)
def bound264 : ℚ := (1317355220642603494149969771671895862207/170769947811413756011250000000000000000000 : ℚ)
theorem bin_264 (N top : ℕ) (ht : 264 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 264, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound264:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid2 row_valid2 row_density2
    (by norm_num) (by norm_num at he ⊢; exact he) N top 264 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee2).A = coeffA264 := by rfl
  have hb : (fee2).C + (fee2).D*(264/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB264 := by
    norm_num [fee2,coeffB264]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 264, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA264:ℝ)*(∑ q ∈ primeBin top 264, 1/(q.totient:ℝ)) + (primeBin top 264).card*(coeffB264:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 264) 13763078 14650720
    coeffA264 coeffB264 (by norm_num [coeffA264]) (by norm_num [coeffB264])
    (fun q hq => RunTwoLateWord264.bin_range top ht hq)
    RunTwoLateWord264.divisors RunTwoLateWord264.blocks RunTwoLateWord264.adjacent_checked RunTwoLateWord264.blocks_checked
    RunTwoMoments263265.reciprocal264 RunTwoMoments263265.count264 RunTwoMoments263265.reciprocal264_checked RunTwoMoments263265.count264_checked
  have hb : (coeffA264:ℝ)*((RunTwoMoments263265.reciprocal264:ℝ)/10^12) +
      (RunTwoMoments263265.count264:ℝ)*(coeffB264:ℝ) = (bound264:ℝ) := by
    norm_num [coeffA264, coeffB264, bound264, RunTwoMoments263265.reciprocal264, RunTwoMoments263265.count264]
  exact (hs.trans hf).trans_eq hb

def selected265 : Fin 532 := 0
def coeffA265 : ℚ := (8966345173/5000000000 : ℚ)
def coeffB265 : ℚ := (29643340500758392816471247/1748684265588876861555200000000000 : ℚ)
def bound265 : ℚ := (105881575362775171656890172795431459791/13661595824913100480900000000000000000000 : ℚ)
theorem bin_265 (N top : ℕ) (ht : 265 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 265, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound265:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid2 row_valid2 row_density2
    (by norm_num) (by norm_num at he ⊢; exact he) N top 265 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee2).A = coeffA265 := by rfl
  have hb : (fee2).C + (fee2).D*(265/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB265 := by
    norm_num [fee2,coeffB265]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 265, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA265:ℝ)*(∑ q ∈ primeBin top 265, 1/(q.totient:ℝ)) + (primeBin top 265).card*(coeffB265:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 265) 14650720 15595610
    coeffA265 coeffB265 (by norm_num [coeffA265]) (by norm_num [coeffB265])
    (fun q hq => RunTwoLateWord265.bin_range top ht hq)
    RunTwoLateWord265.divisors RunTwoLateWord265.blocks RunTwoLateWord265.adjacent_checked RunTwoLateWord265.blocks_checked
    RunTwoMoments263265.reciprocal265 RunTwoMoments263265.count265 RunTwoMoments263265.reciprocal265_checked RunTwoMoments263265.count265_checked
  have hb : (coeffA265:ℝ)*((RunTwoMoments263265.reciprocal265:ℝ)/10^12) +
      (RunTwoMoments263265.count265:ℝ)*(coeffB265:ℝ) = (bound265:ℝ) := by
    norm_num [coeffA265, coeffB265, bound265, RunTwoMoments263265.reciprocal265, RunTwoMoments263265.count265]
  exact (hs.trans hf).trans_eq hb

def selected266 : Fin 532 := 0
def coeffA266 : ℚ := (8966345173/5000000000 : ℚ)
def coeffB266 : ℚ := (371845004193197495426266043/21858553319860960769440000000000000 : ℚ)
def bound266 : ℚ := (5312783646990396205949042086995358560897/683079791245655024045000000000000000000000 : ℚ)
theorem bin_266 (N top : ℕ) (ht : 266 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 266, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound266:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid2 row_valid2 row_density2
    (by norm_num) (by norm_num at he ⊢; exact he) N top 266 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee2).A = coeffA266 := by rfl
  have hb : (fee2).C + (fee2).D*(266/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB266 := by
    norm_num [fee2,coeffB266]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 266, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA266:ℝ)*(∑ q ∈ primeBin top 266, 1/(q.totient:ℝ)) + (primeBin top 266).card*(coeffB266:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 266) 15595610 16601441
    coeffA266 coeffB266 (by norm_num [coeffA266]) (by norm_num [coeffB266])
    (fun q hq => RunTwoLateWord266.bin_range top ht hq)
    RunTwoLateWord266.divisors RunTwoLateWord266.blocks RunTwoLateWord266.adjacent_checked RunTwoLateWord266.blocks_checked
    RunTwoMoments266.reciprocal266 RunTwoMoments266.count266 RunTwoMoments266.reciprocal266_checked RunTwoMoments266.count266_checked
  have hb : (coeffA266:ℝ)*((RunTwoMoments266.reciprocal266:ℝ)/10^12) +
      (RunTwoMoments266.count266:ℝ)*(coeffB266:ℝ) = (bound266:ℝ) := by
    norm_num [coeffA266, coeffB266, bound266, RunTwoMoments266.reciprocal266, RunTwoMoments266.count266]
  exact (hs.trans hf).trans_eq hb

def selected267 : Fin 532 := 0
def coeffA267 : ℚ := (8966345173/5000000000 : ℚ)
def coeffB267 : ℚ := (746296504253830161293282997/43717106639721921538880000000000000 : ℚ)
def bound267 : ℚ := (669622268894113330854640816681056261019/85384973905706878005625000000000000000000 : ℚ)
theorem bin_267 (N top : ℕ) (ht : 267 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 267, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound267:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid2 row_valid2 row_density2
    (by norm_num) (by norm_num at he ⊢; exact he) N top 267 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee2).A = coeffA267 := by rfl
  have hb : (fee2).C + (fee2).D*(267/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB267 := by
    norm_num [fee2,coeffB267]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 267, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA267:ℝ)*(∑ q ∈ primeBin top 267, 1/(q.totient:ℝ)) + (primeBin top 267).card*(coeffB267:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 267) 16601441 17672141
    coeffA267 coeffB267 (by norm_num [coeffA267]) (by norm_num [coeffB267])
    (fun q hq => RunTwoLateWord267.bin_range top ht hq)
    RunTwoLateWord267.divisors RunTwoLateWord267.blocks RunTwoLateWord267.adjacent_checked RunTwoLateWord267.blocks_checked
    RunTwoMoments267.reciprocal267 RunTwoMoments267.count267 RunTwoMoments267.reciprocal267_checked RunTwoMoments267.count267_checked
  have hb : (coeffA267:ℝ)*((RunTwoMoments267.reciprocal267:ℝ)/10^12) +
      (RunTwoMoments267.count267:ℝ)*(coeffB267:ℝ) = (bound267:ℝ) := by
    norm_num [coeffA267, coeffB267, bound267, RunTwoMoments267.reciprocal267, RunTwoMoments267.count267]
  exact (hs.trans hf).trans_eq hb

def selected268 : Fin 532 := 0
def coeffA268 : ℚ := (8966345173/5000000000 : ℚ)
def coeffB268 : ℚ := (187225750030316332933508477/10929276659930480384720000000000000 : ℚ)
def bound268 : ℚ := (1074625216988441603984755906202380187659/136615958249131004809000000000000000000000 : ℚ)
theorem bin_268 (N top : ℕ) (ht : 268 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 268, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound268:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid2 row_valid2 row_density2
    (by norm_num) (by norm_num at he ⊢; exact he) N top 268 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee2).A = coeffA268 := by rfl
  have hb : (fee2).C + (fee2).D*(268/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB268 := by
    norm_num [fee2,coeffB268]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 268, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA268:ℝ)*(∑ q ∈ primeBin top 268, 1/(q.totient:ℝ)) + (primeBin top 268).card*(coeffB268:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 268) 17672141 18811897
    coeffA268 coeffB268 (by norm_num [coeffA268]) (by norm_num [coeffB268])
    (fun q hq => RunTwoLateWord268.bin_range top ht hq)
    RunTwoLateWord268.divisors RunTwoLateWord268.blocks RunTwoLateWord268.adjacent_checked RunTwoLateWord268.blocks_checked
    RunTwoMoments268.reciprocal268 RunTwoMoments268.count268 RunTwoMoments268.reciprocal268_checked RunTwoMoments268.count268_checked
  have hb : (coeffA268:ℝ)*((RunTwoMoments268.reciprocal268:ℝ)/10^12) +
      (RunTwoMoments268.count268:ℝ)*(coeffB268:ℝ) = (bound268:ℝ) := by
    norm_num [coeffA268, coeffB268, bound268, RunTwoMoments268.reciprocal268, RunTwoMoments268.count268]
  exact (hs.trans hf).trans_eq hb

def selected269 : Fin 532 := 0
def coeffA269 : ℚ := (8966345173/5000000000 : ℚ)
def coeffB269 : ℚ := (751509495988700502174784819/43717106639721921538880000000000000 : ℚ)
def bound269 : ℚ := (5410846294937289866589595794009559070571/683079791245655024045000000000000000000000 : ℚ)
theorem bin_269 (N top : ℕ) (ht : 269 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 269, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound269:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid2 row_valid2 row_density2
    (by norm_num) (by norm_num at he ⊢; exact he) N top 269 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee2).A = coeffA269 := by rfl
  have hb : (fee2).C + (fee2).D*(269/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB269 := by
    norm_num [fee2,coeffB269]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 269, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA269:ℝ)*(∑ q ∈ primeBin top 269, 1/(q.totient:ℝ)) + (primeBin top 269).card*(coeffB269:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 269) 18811897 20025160
    coeffA269 coeffB269 (by norm_num [coeffA269]) (by norm_num [coeffB269])
    (fun q hq => RunTwoLateWord269.bin_range top ht hq)
    RunTwoLateWord269.divisors RunTwoLateWord269.blocks RunTwoLateWord269.adjacent_checked RunTwoLateWord269.blocks_checked
    RunTwoMoments269.reciprocal269 RunTwoMoments269.count269 RunTwoMoments269.reciprocal269_checked RunTwoMoments269.count269_checked
  have hb : (coeffA269:ℝ)*((RunTwoMoments269.reciprocal269:ℝ)/10^12) +
      (RunTwoMoments269.count269:ℝ)*(coeffB269:ℝ) = (bound269:ℝ) := by
    norm_num [coeffA269, coeffB269, bound269, RunTwoMoments269.reciprocal269, RunTwoMoments269.count269]
  exact (hs.trans hf).trans_eq hb

def selected270 : Fin 532 := 0
def coeffA270 : ℚ := (8966345173/5000000000 : ℚ)
def coeffB270 : ℚ := (75411599185613567261553573/4371710663972192153888000000000000 : ℚ)
def bound270 : ℚ := (5445829880615808596592783216498294076637/683079791245655024045000000000000000000000 : ℚ)
theorem bin_270 (N top : ℕ) (ht : 270 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 270, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound270:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid2 row_valid2 row_density2
    (by norm_num) (by norm_num at he ⊢; exact he) N top 270 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee2).A = coeffA270 := by rfl
  have hb : (fee2).C + (fee2).D*(270/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB270 := by
    norm_num [fee2,coeffB270]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 270, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA270:ℝ)*(∑ q ∈ primeBin top 270, 1/(q.totient:ℝ)) + (primeBin top 270).card*(coeffB270:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 270) 20025160 21316671
    coeffA270 coeffB270 (by norm_num [coeffA270]) (by norm_num [coeffB270])
    (fun q hq => RunTwoLateWord270.bin_range top ht hq)
    RunTwoLateWord270.divisors RunTwoLateWord270.blocks RunTwoLateWord270.adjacent_checked RunTwoLateWord270.blocks_checked
    RunTwoMoments270.reciprocal270 RunTwoMoments270.count270 RunTwoMoments270.reciprocal270_checked RunTwoMoments270.count270_checked
  have hb : (coeffA270:ℝ)*((RunTwoMoments270.reciprocal270:ℝ)/10^12) +
      (RunTwoMoments270.count270:ℝ)*(coeffB270:ℝ) = (bound270:ℝ) := by
    norm_num [coeffA270, coeffB270, bound270, RunTwoMoments270.reciprocal270, RunTwoMoments270.count270]
  exact (hs.trans hf).trans_eq hb

def selected271 : Fin 532 := 0
def coeffA271 : ℚ := (8966345173/5000000000 : ℚ)
def coeffB271 : ℚ := (756722487723570843056286641/43717106639721921538880000000000000 : ℚ)
def bound271 : ℚ := (1371650433184422849553294484511281300231/170769947811413756011250000000000000000000 : ℚ)
theorem bin_271 (N top : ℕ) (ht : 271 ≤ top)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin top 271, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (bound271:ℝ) := by
  have he : Real.exp (-(191/4:ℝ)) ≤ ((1/(23376565894:ℚ)^2 : ℚ):ℝ) := by
    simpa only [RunTwoLateWindow27.expDen] using RunTwoLateWindow27.exp_full_le
  have hs0 := Section4Integration.RunTwoLateRows49.bin_fee (e := 1/(23376565894:ℚ)^2) fee_valid2 row_valid2 row_density2
    (by norm_num) (by norm_num at he ⊢; exact he) N top 271 (by norm_num) (by norm_num) (by norm_num at hlo ⊢; exact hlo) hhi
  have ha : (fee2).A = coeffA271 := by rfl
  have hb : (fee2).C + (fee2).D*(271/16:ℚ) + (48*17*49/4:ℚ)*(1/(23376565894:ℚ)^2) = coeffB271 := by
    norm_num [fee2,coeffB271]
  rw [ha] at hs0
  norm_num only [Nat.cast_ofNat] at hb hs0
  rw [hb] at hs0
  have hs : (∑ q ∈ primeBin top 271, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤
      (coeffA271:ℝ)*(∑ q ∈ primeBin top 271, 1/(q.totient:ℝ)) + (primeBin top 271).card*(coeffB271:ℝ) := hs0
  have hf := RunOnePrimeMoments.prime_sum_moments (primeBin top 271) 21316671 22691479
    coeffA271 coeffB271 (by norm_num [coeffA271]) (by norm_num [coeffB271])
    (fun q hq => RunTwoLateWord271.bin_range top ht hq)
    RunTwoLateWord271.divisors RunTwoLateWord271.blocks RunTwoLateWord271.adjacent_checked RunTwoLateWord271.blocks_checked
    RunTwoMoments271.reciprocal271 RunTwoMoments271.count271 RunTwoMoments271.reciprocal271_checked RunTwoMoments271.count271_checked
  have hb : (coeffA271:ℝ)*((RunTwoMoments271.reciprocal271:ℝ)/10^12) +
      (RunTwoMoments271.count271:ℝ)*(coeffB271:ℝ) = (bound271:ℝ) := by
    norm_num [coeffA271, coeffB271, bound271, RunTwoMoments271.reciprocal271, RunTwoMoments271.count271]
  exact (hs.trans hf).trans_eq hb

def binBound : ℕ → ℚ
 | 208 => bound208
 | 209 => bound209
 | 210 => bound210
 | 211 => bound211
 | 212 => bound212
 | 213 => bound213
 | 214 => bound214
 | 215 => bound215
 | 216 => bound216
 | 217 => bound217
 | 218 => bound218
 | 219 => bound219
 | 220 => bound220
 | 221 => bound221
 | 222 => bound222
 | 223 => bound223
 | 224 => bound224
 | 225 => bound225
 | 226 => bound226
 | 227 => bound227
 | 228 => bound228
 | 229 => bound229
 | 230 => bound230
 | 231 => bound231
 | 232 => bound232
 | 233 => bound233
 | 234 => bound234
 | 235 => bound235
 | 236 => bound236
 | 237 => bound237
 | 238 => bound238
 | 239 => bound239
 | 240 => bound240
 | 241 => bound241
 | 242 => bound242
 | 243 => bound243
 | 244 => bound244
 | 245 => bound245
 | 246 => bound246
 | 247 => bound247
 | 248 => bound248
 | 249 => bound249
 | 250 => bound250
 | 251 => bound251
 | 252 => bound252
 | 253 => bound253
 | 254 => bound254
 | 255 => bound255
 | 256 => bound256
 | 257 => bound257
 | 258 => bound258
 | 259 => bound259
 | 260 => bound260
 | 261 => bound261
 | 262 => bound262
 | 263 => bound263
 | 264 => bound264
 | 265 => bound265
 | 266 => bound266
 | 267 => bound267
 | 268 => bound268
 | 269 => bound269
 | 270 => bound270
 | 271 => bound271
 | _ => 0
def lateBound : ℚ := (55922063079/250000000000 : ℚ)
theorem bin_upper (j : ℕ) (hj : j ∈ lateBins 271) (N : ℕ)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ q ∈ primeBin 271 j, siftedA true N firstZ q) /
      (mainMass true N * eulerProduct N firstZ) ≤ (binBound j:ℝ) := by
  simp only [lateBins, Finset.mem_Icc] at hj
  obtain ⟨hl,hu⟩ := hj
  interval_cases j
  · exact bin_208 N 271 (by norm_num) hlo hhi
  · exact bin_209 N 271 (by norm_num) hlo hhi
  · exact bin_210 N 271 (by norm_num) hlo hhi
  · exact bin_211 N 271 (by norm_num) hlo hhi
  · exact bin_212 N 271 (by norm_num) hlo hhi
  · exact bin_213 N 271 (by norm_num) hlo hhi
  · exact bin_214 N 271 (by norm_num) hlo hhi
  · exact bin_215 N 271 (by norm_num) hlo hhi
  · exact bin_216 N 271 (by norm_num) hlo hhi
  · exact bin_217 N 271 (by norm_num) hlo hhi
  · exact bin_218 N 271 (by norm_num) hlo hhi
  · exact bin_219 N 271 (by norm_num) hlo hhi
  · exact bin_220 N 271 (by norm_num) hlo hhi
  · exact bin_221 N 271 (by norm_num) hlo hhi
  · exact bin_222 N 271 (by norm_num) hlo hhi
  · exact bin_223 N 271 (by norm_num) hlo hhi
  · exact bin_224 N 271 (by norm_num) hlo hhi
  · exact bin_225 N 271 (by norm_num) hlo hhi
  · exact bin_226 N 271 (by norm_num) hlo hhi
  · exact bin_227 N 271 (by norm_num) hlo hhi
  · exact bin_228 N 271 (by norm_num) hlo hhi
  · exact bin_229 N 271 (by norm_num) hlo hhi
  · exact bin_230 N 271 (by norm_num) hlo hhi
  · exact bin_231 N 271 (by norm_num) hlo hhi
  · exact bin_232 N 271 (by norm_num) hlo hhi
  · exact bin_233 N 271 (by norm_num) hlo hhi
  · exact bin_234 N 271 (by norm_num) hlo hhi
  · exact bin_235 N 271 (by norm_num) hlo hhi
  · exact bin_236 N 271 (by norm_num) hlo hhi
  · exact bin_237 N 271 (by norm_num) hlo hhi
  · exact bin_238 N 271 (by norm_num) hlo hhi
  · exact bin_239 N 271 (by norm_num) hlo hhi
  · exact bin_240 N 271 (by norm_num) hlo hhi
  · exact bin_241 N 271 (by norm_num) hlo hhi
  · exact bin_242 N 271 (by norm_num) hlo hhi
  · exact bin_243 N 271 (by norm_num) hlo hhi
  · exact bin_244 N 271 (by norm_num) hlo hhi
  · exact bin_245 N 271 (by norm_num) hlo hhi
  · exact bin_246 N 271 (by norm_num) hlo hhi
  · exact bin_247 N 271 (by norm_num) hlo hhi
  · exact bin_248 N 271 (by norm_num) hlo hhi
  · exact bin_249 N 271 (by norm_num) hlo hhi
  · exact bin_250 N 271 (by norm_num) hlo hhi
  · exact bin_251 N 271 (by norm_num) hlo hhi
  · exact bin_252 N 271 (by norm_num) hlo hhi
  · exact bin_253 N 271 (by norm_num) hlo hhi
  · exact bin_254 N 271 (by norm_num) hlo hhi
  · exact bin_255 N 271 (by norm_num) hlo hhi
  · exact bin_256 N 271 (by norm_num) hlo hhi
  · exact bin_257 N 271 (by norm_num) hlo hhi
  · exact bin_258 N 271 (by norm_num) hlo hhi
  · exact bin_259 N 271 (by norm_num) hlo hhi
  · exact bin_260 N 271 (by norm_num) hlo hhi
  · exact bin_261 N 271 (by norm_num) hlo hhi
  · exact bin_262 N 271 (by norm_num) hlo hhi
  · exact bin_263 N 271 (by norm_num) hlo hhi
  · exact bin_264 N 271 (by norm_num) hlo hhi
  · exact bin_265 N 271 (by norm_num) hlo hhi
  · exact bin_266 N 271 (by norm_num) hlo hhi
  · exact bin_267 N 271 (by norm_num) hlo hhi
  · exact bin_268 N 271 (by norm_num) hlo hhi
  · exact bin_269 N 271 (by norm_num) hlo hhi
  · exact bin_270 N 271 (by norm_num) hlo hhi
  · exact bin_271 N 271 (by norm_num) hlo hhi
theorem sum_binBound : (∑ j ∈ lateBins 271, binBound j) ≤ 2*lateBound := by decide +kernel

theorem late_bin_debit_le (N : ℕ)
    (hlo : (191/4:ℝ) ≤ Real.log N) (hhi : Real.log N ≤ 49) :
    (∑ j ∈ lateBins 271, ∑ q ∈ primeBin 271 j, siftedA true N firstZ q) /
      normalizingMass true N firstZ / 2 ≤ (lateBound:ℝ) := by
  have hs := Finset.sum_le_sum (s := lateBins 271) (fun j hj => bin_upper j hj N hlo hhi)
  rw [← Finset.sum_div] at hs
  have hsum : (∑ j ∈ lateBins 271, (binBound j:ℝ)) ≤ 2*(lateBound:ℝ) := by
    exact_mod_cast sum_binBound
  change (∑ j ∈ lateBins 271, ∑ q ∈ primeBin 271 j, siftedA true N firstZ q) /
    normalizingMass true N firstZ ≤ _ at hs
  linarith
end
end Section4.RunTwoLateMoment27

import Section4.RunTwoLateEndpoints263265
import Section4.RunTwoLateWord266
import Section4.RunTwoLateWord267
import Section4.RunTwoLateWord268
import Section4.RunTwoLateWord269
import Section4.RunTwoLateWord270
import Section4.RunTwoLateWord271
import Section4.RunTwoLateWord272
import Section4.RunTwoLateWord273
import Section4.RunTwoLateWord274
import Section4.RunTwoLateWord275
import Section4.RunTwoLateWord276
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
namespace Section4.RunTwoLateEndpoints266276
theorem floor266 : ⌊Real.exp ((1/16 : ℝ)*(266 : ℝ))⌋₊ = 16601440 :=
  PrunedLogEndpoint.floor_eq 266 16601440 22 (by decide +kernel)
theorem floor267 : ⌊Real.exp ((1/16 : ℝ)*(267 : ℝ))⌋₊ = 17672140 :=
  PrunedLogEndpoint.floor_eq 267 17672140 22 (by decide +kernel)
theorem floor268 : ⌊Real.exp ((1/16 : ℝ)*(268 : ℝ))⌋₊ = 18811896 :=
  PrunedLogEndpoint.floor_eq 268 18811896 22 (by decide +kernel)
theorem floor269 : ⌊Real.exp ((1/16 : ℝ)*(269 : ℝ))⌋₊ = 20025159 :=
  PrunedLogEndpoint.floor_eq 269 20025159 22 (by decide +kernel)
theorem floor270 : ⌊Real.exp ((1/16 : ℝ)*(270 : ℝ))⌋₊ = 21316670 :=
  PrunedLogEndpoint.floor_eq 270 21316670 22 (by decide +kernel)
theorem floor271 : ⌊Real.exp ((1/16 : ℝ)*(271 : ℝ))⌋₊ = 22691478 :=
  PrunedLogEndpoint.floor_eq 271 22691478 22 (by decide +kernel)
theorem floor272 : ⌊Real.exp ((1/16 : ℝ)*(272 : ℝ))⌋₊ = 24154952 :=
  PrunedLogEndpoint.floor_eq 272 24154952 22 (by decide +kernel)
theorem floor273 : ⌊Real.exp ((1/16 : ℝ)*(273 : ℝ))⌋₊ = 25712813 :=
  PrunedLogEndpoint.floor_eq 273 25712813 22 (by decide +kernel)
theorem floor274 : ⌊Real.exp ((1/16 : ℝ)*(274 : ℝ))⌋₊ = 27371147 :=
  PrunedLogEndpoint.floor_eq 274 27371147 22 (by decide +kernel)
theorem floor275 : ⌊Real.exp ((1/16 : ℝ)*(275 : ℝ))⌋₊ = 29136434 :=
  PrunedLogEndpoint.floor_eq 275 29136434 22 (by decide +kernel)
theorem floor276 : ⌊Real.exp ((1/16 : ℝ)*(276 : ℝ))⌋₊ = 31015573 :=
  PrunedLogEndpoint.floor_eq 276 31015573 24 (by decide +kernel)
end Section4.RunTwoLateEndpoints266276
namespace Section4.RunTwoLateWord266
open Section4.RosserLogBins Section4.RunOnePrunedSource
theorem bin_range (top : ℕ) (ht : 266 ≤ top) {q : ℕ} (hq : q ∈ primeBin top 266) :
    q.Prime ∧ 15595610 ≤ q ∧ q < 16601441 := by
  have h := (mem_oddBin_floor (1/16) (by norm_num) top 266 (by norm_num) ht q).mp
    (List.mem_toFinset.mp hq)
  rw [show 266-1=265 by norm_num] at h
  have h0 := RunTwoLateEndpoints263265.floor265
  have h1 := RunTwoLateEndpoints266276.floor266
  norm_num only [Nat.cast_ofNat] at h h0 h1
  rw [h0,h1] at h
  exact ⟨h.1, by omega, by omega⟩
end Section4.RunTwoLateWord266
namespace Section4.RunTwoLateWord267
open Section4.RosserLogBins Section4.RunOnePrunedSource
theorem bin_range (top : ℕ) (ht : 267 ≤ top) {q : ℕ} (hq : q ∈ primeBin top 267) :
    q.Prime ∧ 16601441 ≤ q ∧ q < 17672141 := by
  have h := (mem_oddBin_floor (1/16) (by norm_num) top 267 (by norm_num) ht q).mp
    (List.mem_toFinset.mp hq)
  rw [show 267-1=266 by norm_num] at h
  have h0 := RunTwoLateEndpoints266276.floor266
  have h1 := RunTwoLateEndpoints266276.floor267
  norm_num only [Nat.cast_ofNat] at h h0 h1
  rw [h0,h1] at h
  exact ⟨h.1, by omega, by omega⟩
end Section4.RunTwoLateWord267
namespace Section4.RunTwoLateWord268
open Section4.RosserLogBins Section4.RunOnePrunedSource
theorem bin_range (top : ℕ) (ht : 268 ≤ top) {q : ℕ} (hq : q ∈ primeBin top 268) :
    q.Prime ∧ 17672141 ≤ q ∧ q < 18811897 := by
  have h := (mem_oddBin_floor (1/16) (by norm_num) top 268 (by norm_num) ht q).mp
    (List.mem_toFinset.mp hq)
  rw [show 268-1=267 by norm_num] at h
  have h0 := RunTwoLateEndpoints266276.floor267
  have h1 := RunTwoLateEndpoints266276.floor268
  norm_num only [Nat.cast_ofNat] at h h0 h1
  rw [h0,h1] at h
  exact ⟨h.1, by omega, by omega⟩
end Section4.RunTwoLateWord268
namespace Section4.RunTwoLateWord269
open Section4.RosserLogBins Section4.RunOnePrunedSource
theorem bin_range (top : ℕ) (ht : 269 ≤ top) {q : ℕ} (hq : q ∈ primeBin top 269) :
    q.Prime ∧ 18811897 ≤ q ∧ q < 20025160 := by
  have h := (mem_oddBin_floor (1/16) (by norm_num) top 269 (by norm_num) ht q).mp
    (List.mem_toFinset.mp hq)
  rw [show 269-1=268 by norm_num] at h
  have h0 := RunTwoLateEndpoints266276.floor268
  have h1 := RunTwoLateEndpoints266276.floor269
  norm_num only [Nat.cast_ofNat] at h h0 h1
  rw [h0,h1] at h
  exact ⟨h.1, by omega, by omega⟩
end Section4.RunTwoLateWord269
namespace Section4.RunTwoLateWord270
open Section4.RosserLogBins Section4.RunOnePrunedSource
theorem bin_range (top : ℕ) (ht : 270 ≤ top) {q : ℕ} (hq : q ∈ primeBin top 270) :
    q.Prime ∧ 20025160 ≤ q ∧ q < 21316671 := by
  have h := (mem_oddBin_floor (1/16) (by norm_num) top 270 (by norm_num) ht q).mp
    (List.mem_toFinset.mp hq)
  rw [show 270-1=269 by norm_num] at h
  have h0 := RunTwoLateEndpoints266276.floor269
  have h1 := RunTwoLateEndpoints266276.floor270
  norm_num only [Nat.cast_ofNat] at h h0 h1
  rw [h0,h1] at h
  exact ⟨h.1, by omega, by omega⟩
end Section4.RunTwoLateWord270
namespace Section4.RunTwoLateWord271
open Section4.RosserLogBins Section4.RunOnePrunedSource
theorem bin_range (top : ℕ) (ht : 271 ≤ top) {q : ℕ} (hq : q ∈ primeBin top 271) :
    q.Prime ∧ 21316671 ≤ q ∧ q < 22691479 := by
  have h := (mem_oddBin_floor (1/16) (by norm_num) top 271 (by norm_num) ht q).mp
    (List.mem_toFinset.mp hq)
  rw [show 271-1=270 by norm_num] at h
  have h0 := RunTwoLateEndpoints266276.floor270
  have h1 := RunTwoLateEndpoints266276.floor271
  norm_num only [Nat.cast_ofNat] at h h0 h1
  rw [h0,h1] at h
  exact ⟨h.1, by omega, by omega⟩
end Section4.RunTwoLateWord271
namespace Section4.RunTwoLateWord272
open Section4.RosserLogBins Section4.RunOnePrunedSource
theorem bin_range (top : ℕ) (ht : 272 ≤ top) {q : ℕ} (hq : q ∈ primeBin top 272) :
    q.Prime ∧ 22691479 ≤ q ∧ q < 24154953 := by
  have h := (mem_oddBin_floor (1/16) (by norm_num) top 272 (by norm_num) ht q).mp
    (List.mem_toFinset.mp hq)
  rw [show 272-1=271 by norm_num] at h
  have h0 := RunTwoLateEndpoints266276.floor271
  have h1 := RunTwoLateEndpoints266276.floor272
  norm_num only [Nat.cast_ofNat] at h h0 h1
  rw [h0,h1] at h
  exact ⟨h.1, by omega, by omega⟩
end Section4.RunTwoLateWord272
namespace Section4.RunTwoLateWord273
open Section4.RosserLogBins Section4.RunOnePrunedSource
theorem bin_range (top : ℕ) (ht : 273 ≤ top) {q : ℕ} (hq : q ∈ primeBin top 273) :
    q.Prime ∧ 24154953 ≤ q ∧ q < 25712814 := by
  have h := (mem_oddBin_floor (1/16) (by norm_num) top 273 (by norm_num) ht q).mp
    (List.mem_toFinset.mp hq)
  rw [show 273-1=272 by norm_num] at h
  have h0 := RunTwoLateEndpoints266276.floor272
  have h1 := RunTwoLateEndpoints266276.floor273
  norm_num only [Nat.cast_ofNat] at h h0 h1
  rw [h0,h1] at h
  exact ⟨h.1, by omega, by omega⟩
end Section4.RunTwoLateWord273
namespace Section4.RunTwoLateWord274
open Section4.RosserLogBins Section4.RunOnePrunedSource
theorem bin_range (top : ℕ) (ht : 274 ≤ top) {q : ℕ} (hq : q ∈ primeBin top 274) :
    q.Prime ∧ 25712814 ≤ q ∧ q < 27371148 := by
  have h := (mem_oddBin_floor (1/16) (by norm_num) top 274 (by norm_num) ht q).mp
    (List.mem_toFinset.mp hq)
  rw [show 274-1=273 by norm_num] at h
  have h0 := RunTwoLateEndpoints266276.floor273
  have h1 := RunTwoLateEndpoints266276.floor274
  norm_num only [Nat.cast_ofNat] at h h0 h1
  rw [h0,h1] at h
  exact ⟨h.1, by omega, by omega⟩
end Section4.RunTwoLateWord274
namespace Section4.RunTwoLateWord275
open Section4.RosserLogBins Section4.RunOnePrunedSource
theorem bin_range (top : ℕ) (ht : 275 ≤ top) {q : ℕ} (hq : q ∈ primeBin top 275) :
    q.Prime ∧ 27371148 ≤ q ∧ q < 29136435 := by
  have h := (mem_oddBin_floor (1/16) (by norm_num) top 275 (by norm_num) ht q).mp
    (List.mem_toFinset.mp hq)
  rw [show 275-1=274 by norm_num] at h
  have h0 := RunTwoLateEndpoints266276.floor274
  have h1 := RunTwoLateEndpoints266276.floor275
  norm_num only [Nat.cast_ofNat] at h h0 h1
  rw [h0,h1] at h
  exact ⟨h.1, by omega, by omega⟩
end Section4.RunTwoLateWord275
namespace Section4.RunTwoLateWord276
open Section4.RosserLogBins Section4.RunOnePrunedSource
theorem bin_range (top : ℕ) (ht : 276 ≤ top) {q : ℕ} (hq : q ∈ primeBin top 276) :
    q.Prime ∧ 29136435 ≤ q ∧ q < 31015574 := by
  have h := (mem_oddBin_floor (1/16) (by norm_num) top 276 (by norm_num) ht q).mp
    (List.mem_toFinset.mp hq)
  rw [show 276-1=275 by norm_num] at h
  have h0 := RunTwoLateEndpoints266276.floor275
  have h1 := RunTwoLateEndpoints266276.floor276
  norm_num only [Nat.cast_ofNat] at h h0 h1
  rw [h0,h1] at h
  exact ⟨h.1, by omega, by omega⟩
end Section4.RunTwoLateWord276

import Section4Integration.Run1FiniteMeans
import FirstCellRMomentCertificates

/-! Actual original Run1 source index2 broad-r moments. The original N-coprimality
and asymmetric ramp stay on the left. In particular the right edge is U+4/5,
not the earlier first-cell U+1/100. The closed lower endpoint is paid explicitly.
This is a moment certificate, not a character budget. -/
namespace Section4Integration.Run2RMomentCertificates
open Real Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters Section4Integration.Run1OwnedGroups
open Section4Integration.Run1FiniteMeans Section4Integration.Run1GroupedCharacters
open FirstCellPrimitiveMoments FirstCellCharacterAverage FirstCellSharpSpacing
open FirstCellQMomentCertificates (density_nonneg correction_nonneg)
open FirstCellRMomentCertificates (sum_logPrimeBin_le_abel companionCap companionCap_nonneg companion_logBin_point_le)
open TripleRealBinAbel435 ChenSections.SharedWindows Section4.WeightedConvertedTriple
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

/-- Original Run1 source index2, not the second group or a first-cell subwindow. -/
theorem source_log_interval :
    logLeft (2:Fin 16) = (173:ℚ)/4 ∧ logRight (2:Fin 16) = (347:ℚ)/8 := by
  norm_num [logLeft, logRight]

/-- The q cuts coincide with source index1, but this does not identify R carriers. -/
theorem qCuts_eq_index1 (i : Fin 5) :
    qLeft (2:Fin 16) i = qLeft (1:Fin 16) i ∧
    qRight (2:Fin 16) i = qRight (1:Fin 16) i := by
  fin_cases i <;> norm_num [qLeft, qRight, cut64, base64, top64,
    strategy, entry, strategyRun001]

/-- Both logarithmic R endpoints shift by 1/16; no prime-set equality is assumed. -/
theorem rGeometry_shift_index1 (i : Fin 5) :
    logY (2:Fin 16) = logY (1:Fin 16) + 1/16 ∧
    Run1OwnedGroups.upper (2:Fin 16) i = Run1OwnedGroups.upper (1:Fin 16) i + 1/16 ∧
    middle (2:Fin 16) i = middle (1:Fin 16) i + 1/16 := by
  fin_cases i <;> norm_num [logY, Run1OwnedGroups.upper, middle, logRight,
    qLeft, cut64, base64, top64, strategy, entry, strategyRun001]

def upperLog (i : Fin 5) : ℝ := (Run1OwnedGroups.upper (2:Fin 16) i:ℝ)+4/5

theorem lowerLog_eq : (Run1OwnedGroups.logY (2:Fin 16):ℝ)-1/100 = 6121/400 := by
  norm_num [Run1OwnedGroups.logY, strategy, entry, strategyRun001]

theorem upperLog_eq (i : Fin 5) : upperLog i =
    (![79160,70910,64010,57910,54360] i:ℝ)/3200 := by
  fin_cases i <;> norm_num [upperLog, Run1OwnedGroups.upper, logRight, qLeft,
    cut64, base64, top64, logY, strategy, entry, strategyRun001]

def rDiagonal (N : ℕ) (i : Fin 5) : ℝ :=
  diagonalMoment (runR N (2:Fin 16) i) (wholeWeight (2:Fin 16) i)
def rCompanion (N : ℕ) (i : Fin 5) : ℝ :=
  companionSpacing (runR N (2:Fin 16) i) (exp (upperLog i))
def rSpan (i : Fin 5) : ℝ := exp (upperLog i)-exp (6121/400)

def rCount (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 1209
  | 1 => 879
  | 2 => 603
  | 3 => 359
  | _ => 217

def rEdge (i : Fin 5) (k : ℕ) : ℝ :=
  max (6121/400) (min (upperLog i) ((1958+(k:ℝ))/128))

theorem upper_geometry (i : Fin 5) :
    (6121/400:ℝ) ≤ upperLog i ∧ upperLog i ≤ 43 := by
  fin_cases i <;> norm_num [upperLog_eq]

theorem rEdge_zero (i : Fin 5) : rEdge i 0 = 6121/400 := by
  fin_cases i <;> norm_num [rEdge,upperLog_eq]

theorem rEdge_last (i : Fin 5) : rEdge i (rCount i) = upperLog i := by
  fin_cases i <;> norm_num [rEdge,rCount,upperLog_eq]

theorem rEdge_mono (i : Fin 5) : Monotone (rEdge i) := by
  intro k l h
  unfold rEdge
  apply max_le_max_left
  apply min_le_min_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hk : (k:ℝ) ≤ l := by exact_mod_cast h
  linarith

theorem rEdge_lower (i : Fin 5) (k : ℕ) : (6121/400:ℝ) ≤ rEdge i k := le_max_left _ _

theorem rEdge_domain (i : Fin 5) (k : ℕ) : (381/25:ℝ) ≤ rEdge i k :=
  (by norm_num : (381/25:ℝ) ≤ 6121/400).trans (rEdge_lower i k)

theorem rEdge_upper (i : Fin 5) (k : ℕ) : rEdge i k ≤ upperLog i :=
  max_le (upper_geometry i).1 (min_le_left _ _)

/-- Adding one endpoint is sufficient even if exp(6121/400) were an integer.
This does not discard the closed-left endpoint of the actual carrier. -/
theorem sum_active_le_boundary_add_logBin (N : ℕ) (i : Fin 5)
    (F : ℕ → ℝ) (hF : ∀ p, 0 ≤ F p) (c : ℝ) (hc : 0 ≤ c)
    (hboundary : ∀ p ∈ runR N (2:Fin 16) i, log (p:ℝ) = 6121/400 → F p ≤ c) :
    (∑ p ∈ runR N (2:Fin 16) i, F p) ≤
      c + ∑ p ∈ logPrimeBin (6121/400) (upperLog i), F p := by
  let B : Finset ℕ := (runR N (2:Fin 16) i).filter fun (p : ℕ) => log (p:ℝ) = 6121/400
  have hb (p : ℕ) (hp : p ∈ B) : p ∈ runR N (2:Fin 16) i ∧ log (p:ℝ) = 6121/400 :=
    Finset.mem_filter.mp hp
  have hcard : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have hp0 : (0:ℝ) < p := by exact_mod_cast (mem_runR.mp (hb p hp).1).1.pos
    have hq0 : (0:ℝ) < q := by exact_mod_cast (mem_runR.mp (hb q hq).1).1.pos
    have he : (p:ℝ) = (q:ℝ) := by
      calc
        _ = exp (log (p:ℝ)) := (exp_log hp0).symm
        _ = exp (log (q:ℝ)) := by rw [(hb p hp).2, (hb q hq).2]
        _ = _ := exp_log hq0
    exact_mod_cast he
  have hsum : (∑ p ∈ B, F p) ≤ c := by
    calc
      _ ≤ ∑ p ∈ B, c := Finset.sum_le_sum fun p hp => hboundary p (hb p hp).1 (hb p hp).2
      _ = (B.card:ℝ)*c := by simp
      _ ≤ c := by
        have hcard' : (B.card:ℝ) ≤ 1 := by exact_mod_cast hcard
        nlinarith
  have hsub : runR N (2:Fin 16) i ⊆ B ∪ logPrimeBin (6121/400) (upperLog i) := by
    intro p hp
    have h := mem_runR.mp hp
    have hlo : (6121/400:ℝ) ≤ log (p:ℝ) := by simpa only [lowerLog_eq] using h.2.2.1
    by_cases heq : log (p:ℝ) = 6121/400
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,heq⟩)
    · exact Finset.mem_union_right _ (mem_logPrimeBin.mpr
        ⟨h.1, lt_of_le_of_ne hlo (Ne.symm heq), h.2.2.2⟩)
  have hdis : Disjoint B (logPrimeBin (6121/400) (upperLog i)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hh := (mem_logPrimeBin.mp hq).2.1
    rw [(hb p hp).2] at hh
    exact (lt_irrefl _ hh)
  calc
    _ ≤ ∑ p ∈ B ∪ logPrimeBin (6121/400) (upperLog i), F p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hF p)
    _ = (∑ p ∈ B, F p) + ∑ p ∈ logPrimeBin (6121/400) (upperLog i), F p :=
      Finset.sum_union hdis
    _ ≤ _ := add_le_add hsum le_rfl

/-- Finite signed-Abel diagonal certificate. The actual ramp weight is bounded
by one, but its carrier is not replaced on the left. -/
def rDiagonalCeiling (i : Fin 5) : ℝ :=
  1/exp (6121/400) + abelUpper (rEdge i) (fun _ => 1) (rCount i)

theorem reciprocal_rBin_le (i : Fin 5) :
    (∑ p ∈ logPrimeBin (6121/400) (upperLog i), 1/(p:ℝ)) ≤
      abelUpper (rEdge i) (fun _ => 1) (rCount i) := by
  have h := sum_logPrimeBin_le_abel (rEdge i) (rCount i) (fun p => 1/(p:ℝ))
    (fun _ => 1) (rEdge_mono i) (fun k _ => rEdge_domain i k)
    (by intros; norm_num) (by intros; simp)
  simpa only [rEdge_zero, rEdge_last] using h

theorem rDiagonalCeiling_nonneg (i : Fin 5) : 0 ≤ rDiagonalCeiling i := by
  have hh : (0:ℝ) ≤ abelUpper (rEdge i) (fun _ => 1) (rCount i) :=
    (reciprocal_nonneg _ _).trans (reciprocal_rBin_le i)
  exact add_nonneg (by positivity) hh

theorem actual_rDiagonal_le (N : ℕ) (i : Fin 5) : rDiagonal N i ≤ rDiagonalCeiling i := by
  have ha := sum_active_le_boundary_add_logBin N i (fun p => 1/(p:ℝ))
    (by intros; positivity) (1/exp (6121/400)) (by positivity) (by
      intro p hp he
      have hp0 : (0:ℝ) < p := by exact_mod_cast (mem_runR.mp hp).1.pos
      have hpe : (p:ℝ) = exp (6121/400) := by rw [← he, exp_log hp0]
      simp only [hpe, le_refl])
  calc
    _ ≤ ∑ p ∈ runR N (2:Fin 16) i, 1/(p:ℝ) := by
      unfold rDiagonal diagonalMoment
      apply Finset.sum_le_sum
      intro p _
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      simpa using pow_le_pow_left₀ (norm_nonneg (wholeWeight (2:Fin 16) i p))
        (wholeWeight_norm_le_one (2:Fin 16) i p) 2
    _ ≤ _ := ha.trans (add_le_add le_rfl (reciprocal_rBin_le i))

def rCompanionWeight (i : Fin 5) (k : ℕ) : ℝ :=
  companionCap (exp (upperLog i)) (rEdge i (k-1)) (rEdge i k)

def rCompanionBoundary (i : Fin 5) : ℝ :=
  max 0 (2*(sqrt (exp (upperLog i)) / sqrt (exp (6121/400))-1))

def rCompanionCeiling (i : Fin 5) : ℝ :=
  rCompanionBoundary i + abelUpper (rEdge i) (rCompanionWeight i) (rCount i)

theorem companion_rBin_le (i : Fin 5) :
    (∑ p ∈ logPrimeBin (6121/400) (upperLog i),
      max 0 (2*(sqrt (exp (upperLog i)) / sqrt (p:ℝ)-1))) ≤
      abelUpper (rEdge i) (rCompanionWeight i) (rCount i) := by
  have h := sum_logPrimeBin_le_abel (rEdge i) (rCount i)
    (fun p => max 0 (2*(sqrt (exp (upperLog i)) / sqrt (p:ℝ)-1)))
    (rCompanionWeight i) (rEdge_mono i) (fun k _ => rEdge_domain i k)
    (fun k _ => companionCap_nonneg _ _ _) (fun k _ p hp => companion_logBin_point_le _ _ _ hp)
  simpa only [rEdge_zero, rEdge_last] using h

theorem rCompanionCeiling_nonneg (i : Fin 5) : 0 ≤ rCompanionCeiling i := by
  have hs : (0:ℝ) ≤ ∑ p ∈ logPrimeBin (6121/400) (upperLog i),
      max 0 (2*(sqrt (exp (upperLog i)) / sqrt (p:ℝ)-1)) :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  exact add_nonneg (le_max_left _ _) (hs.trans (companion_rBin_le i))

theorem actual_rCompanion_le (N : ℕ) (i : Fin 5) : rCompanion N i ≤ rCompanionCeiling i := by
  have ha := sum_active_le_boundary_add_logBin N i
    (fun p => max 0 (2*(sqrt (exp (upperLog i)) / sqrt (p:ℝ)-1)))
    (fun _ => le_max_left _ _) (rCompanionBoundary i) (le_max_left _ _) (by
      intro p hp he
      have hp0 : (0:ℝ) < p := by exact_mod_cast (mem_runR.mp hp).1.pos
      have hpe : (p:ℝ) = exp (6121/400) := by rw [← he, exp_log hp0]
      simp only [hpe, rCompanionBoundary, le_refl])
  unfold rCompanion companionSpacing
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun p _ => le_max_right _ _)).trans
    (ha.trans (add_le_add le_rfl (companion_rBin_le i)))

theorem rSpan_nonneg (i : Fin 5) : 0 ≤ rSpan i := by
  apply sub_nonneg.mpr
  exact exp_le_exp.mpr (upper_geometry i).1

theorem rWindow_span (N : ℕ) (i : Fin 5) :
    (rWindow N (2:Fin 16) i).upper-(rWindow N (2:Fin 16) i).lower = rSpan i := by
  simp only [rWindow,rSpan,upperLog,lowerLog_eq]

def rFibreCertificate (f : ℕ) (i : Fin 5) : ℝ :=
  let D := rDiagonalCeiling i
  let C := rCompanionCeiling i
  min (D+C/f) (D*density f + min (D*rSpan i/2) C*correction f)

theorem actual_ceiling_le_certificate (N f : ℕ) (i : Fin 5) :
    Run1FiniteMeans.ceiling (rWindow N (2:Fin 16) i) f ≤ rFibreCertificate f i := by
  have hD := actual_rDiagonal_le N i
  have hC := actual_rCompanion_le N i
  unfold Run1FiniteMeans.ceiling
  rw [rWindow_span]
  change min (rDiagonal N i + rCompanion N i / f)
    (rDiagonal N i * density f + min (rDiagonal N i * rSpan i / 2)
      (rCompanion N i) * correction f) ≤ _
  apply min_le_min
  · exact add_le_add hD (div_le_div_of_nonneg_right hC (Nat.cast_nonneg f))
  · exact add_le_add (mul_le_mul_of_nonneg_right hD (density_nonneg f))
      (mul_le_mul_of_nonneg_right
        (min_le_min (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hD (rSpan_nonneg i)) (by norm_num)) hC)
        (correction_nonneg f))

theorem actual_primitive_mean_le_certificate (N f : ℕ) (i : Fin 5)
    (hf : 0<f) (hs : Squarefree f) (ho : Odd f) (t : ℝ) :
    (∑ ψ ∈ conductorFibre f,
      ‖weightedThirdColumn (runR N (2:Fin 16) i) (wholeWeight (2:Fin 16) i) ψ t‖^2) /
      f.totient ≤ rFibreCertificate f i :=
  (primitive_mean_le (rWindow N (2:Fin 16) i) hf hs ho t).trans
    (actual_ceiling_le_certificate N f i)

end
end Section4Integration.Run2RMomentCertificates

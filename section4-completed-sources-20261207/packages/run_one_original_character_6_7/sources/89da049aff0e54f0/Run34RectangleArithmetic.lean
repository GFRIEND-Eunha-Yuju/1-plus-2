import Section4Integration.Run34AbelBound
import ChenSections.LowerRowProofTrans

/-! One two-sided Fourier cap enclosure for all 80 shifts of each original
paperCell 3 and 4. Both interval ends are retained for signed Abel sums. -/
namespace Section4Integration.Run2RectangleCap
open ChenSections.LowerRowProof Run34AbelBound
open SourceCumulativeZeroEnvelope PlateauEndpointFourier
open SharpPrimePlateauEnvelope.Shells
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def box (x : ℝ) (lo hi : ℚ) (h : (lo:ℝ) ≤ x ∧ x ≤ (hi:ℝ)) : Bound x :=
  ⟨lo, hi, true, fun _ => h⟩

def minimum {x y : ℝ} (a : Bound x) (b : Bound y) : Bound (min x y) where
  lo := min a.lo b.lo
  hi := min a.hi b.hi
  valid := a.valid && b.valid
  sound h := by
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    have ah := a.sound ha
    have bh := b.sound hb
    push_cast
    exact ⟨min_le_min ah.1 bh.1, min_le_min ah.2 bh.2⟩

def square {x : ℝ} (a : Bound x) : Bound (x^2) :=
  (a.mul a).transport (by ring)

def logPos {x : ℝ} (a : Bound x) : Bound (Real.log x) where
  lo := (Bound.logarithm a.lo).lo
  hi := (Bound.logarithm a.hi).hi
  valid := a.valid && decide (0 < a.lo) &&
    (Bound.logarithm a.lo).valid && (Bound.logarithm a.hi).valid
  sound h := by
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha,hp⟩,hl⟩,hu⟩ := h
    have hx := a.sound ha
    have hpR : (0:ℝ) < (a.lo:ℝ) := by exact_mod_cast hp
    exact ⟨((Bound.logarithm a.lo).sound hl).1.trans
      (Real.log_le_log hpR hx.1),
      (Real.log_le_log (hpR.trans_le hx.1) hx.2).trans
        ((Bound.logarithm a.hi).sound hu).2⟩

def mass {A U : ℝ} (a : Bound A) (u : Bound U) :
    Bound (plateauM0 (1/100) A U) :=
  (logPos ((u.add (Bound.exact (1/100))).divPos
    (a.sub (Bound.exact (1/100))))).transport (by norm_num [plateauM0])

def endpoint {A U : ℝ} (a : Bound A) (u : Bound U) (t : ℚ) :
    Bound (endpointEnvelope (1/100) A U (t:ℝ)) :=
  let eta := Bound.exact (1/100)
  let two := Bound.exact 2
  let radius := Bound.exact t
  let left := minimum a.invPos ((two.divPos (eta.mul (a.sub eta))).divPos radius)
  let right := minimum u.invPos
    (((two.mul (u.add eta)).divPos (eta.mul (square u))).divPos radius)
  let middle := minimum (a.invPos.sub u.invPos)
    ((two.divPos (square a)).divPos radius)
  (((left.add right).add middle).divPos radius).transport
    (by norm_num [endpointEnvelope])

def quadratic {A U : ℝ} (a : Bound A) (u : Bound U) :
    Bound (plateauRefinedQuadratic (1/100) A U) :=
  let eta := Bound.exact (1/100)
  let two := Bound.exact 2
  (((two.divPos (eta.mul (a.sub eta))).add
    (two.divPos (eta.mul u))).add (two.divPos (square a))).transport
      (by norm_num [plateauRefinedQuadratic])

def cap {A U : ℝ} (a : Bound A) (u : Bound U) (t : ℚ) :
    Bound (plateauCap (1/100) A U (t:ℝ)) :=
  if ht : t ≤ 0 then
    (mass a u).transport (by
      have htR : (t:ℝ) ≤ 0 := by exact_mod_cast ht
      simp [plateauCap, htR])
  else
    let radius := Bound.exact t
    let linear := ((Bound.exact 2).divPos a).divPos radius
    let quad := (quadratic a u).divPos (square radius)
    (minimum (endpoint a u t) (minimum (mass a u) (minimum linear quad))).transport
      (by
        have hpR : (0:ℝ) < (t:ℝ) := by exact_mod_cast (lt_of_not_ge ht)
        simp [plateauCap, eq9Envelope, not_le_of_gt hpR, hpR.ne', abs_of_pos hpR,
          plateauLinear])

theorem same_inv {x y : ℝ} {a : Bound x} {b : Bound y}
    (h : SameData a b) : SameData a.invPos b.invPos := by
  rcases h with ⟨h1,h2,h3⟩
  simp only [SameData, Bound.invPos, h1,h2,h3,and_self]

theorem same_div {x y z w : ℝ} {a : Bound x} {b : Bound y}
    {c : Bound z} {d : Bound w} (h : SameData a b) (k : SameData c d) :
    SameData (a.divPos c) (b.divPos d) := same_mul h (same_inv k)

theorem same_minimum {x y z w : ℝ} {a : Bound x} {b : Bound y}
    {c : Bound z} {d : Bound w} (h : SameData a b) (k : SameData c d) :
    SameData (minimum a c) (minimum b d) := by
  rcases h with ⟨h1,h2,h3⟩
  rcases k with ⟨k1,k2,k3⟩
  simp only [SameData, minimum, h1,h2,h3,k1,k2,k3,and_self]

theorem same_log {x y : ℝ} {a : Bound x} {b : Bound y}
    (h : SameData a b) : SameData (logPos a) (logPos b) := by
  rcases h with ⟨h1,h2,h3⟩
  have hl := congrArg (fun q : ℚ => (Bound.logarithm q).lo) h1
  have hu := congrArg (fun q : ℚ => (Bound.logarithm q).hi) h2
  have hv1 := congrArg (fun q : ℚ => (Bound.logarithm q).valid) h1
  have hv2 := congrArg (fun q : ℚ => (Bound.logarithm q).valid) h2
  have hd := congrArg (fun q : ℚ => decide (0 < q)) h1
  exact ⟨hl, hu, by simp only [logPos, h3, hd, hv1, hv2]⟩

theorem same_square {x y : ℝ} {a : Bound x} {b : Bound y}
    (h : SameData a b) : SameData (square a) (square b) := same_mul h h

theorem same_mass {A U A' U' : ℝ}
    {a : Bound A} {u : Bound U} {a' : Bound A'} {u' : Bound U'}
    (ha : SameData a a') (hu : SameData u u') :
    SameData (mass a u) (mass a' u') :=
  same_log (same_div (same_add hu ⟨rfl,rfl,rfl⟩) (same_sub ha ⟨rfl,rfl,rfl⟩))

theorem same_endpoint {A U A' U' : ℝ}
    {a : Bound A} {u : Bound U} {a' : Bound A'} {u' : Bound U'}
    (ha : SameData a a') (hu : SameData u u') (t : ℚ) :
    SameData (endpoint a u t) (endpoint a' u' t) := by
  have he : SameData (Bound.exact (1/100)) (Bound.exact (1/100)) := ⟨rfl,rfl,rfl⟩
  have htwo : SameData (Bound.exact 2) (Bound.exact 2) := ⟨rfl,rfl,rfl⟩
  have ht : SameData (Bound.exact t) (Bound.exact t) := ⟨rfl,rfl,rfl⟩
  exact same_div (same_add (same_add
    (same_minimum (same_inv ha) (same_div (same_div htwo (same_mul he (same_sub ha he))) ht))
    (same_minimum (same_inv hu) (same_div (same_div (same_mul htwo (same_add hu he))
      (same_mul he (same_square hu))) ht)))
    (same_minimum (same_sub (same_inv ha) (same_inv hu))
      (same_div (same_div htwo (same_square ha)) ht))) ht

theorem same_quadratic {A U A' U' : ℝ}
    {a : Bound A} {u : Bound U} {a' : Bound A'} {u' : Bound U'}
    (ha : SameData a a') (hu : SameData u u') :
    SameData (quadratic a u) (quadratic a' u') := by
  have he : SameData (Bound.exact (1/100)) (Bound.exact (1/100)) := ⟨rfl,rfl,rfl⟩
  have htwo : SameData (Bound.exact 2) (Bound.exact 2) := ⟨rfl,rfl,rfl⟩
  exact same_add (same_add (same_div htwo (same_mul he (same_sub ha he)))
    (same_div htwo (same_mul he hu))) (same_div htwo (same_square ha))

/-- Compositional data congruence. Each operation is handled while its
endpoints are symbolic; no concrete log table or count ledger is unfolded. -/
theorem cap_same {A U A' U' : ℝ}
    {a : Bound A} {u : Bound U} {a' : Bound A'} {u' : Bound U'}
    (ha : SameData a a') (hu : SameData u u') (t : ℚ) :
    SameData (cap a u t) (cap a' u' t) := by
  by_cases ht : t ≤ 0
  · simp only [cap, dite_eq_left ht]
    exact same_mass ha hu
  · simp only [cap, dite_eq_right ht]
    exact same_minimum (same_endpoint ha hu t) (same_minimum (same_mass ha hu)
      (same_minimum (same_div (same_div ⟨rfl,rfl,rfl⟩ ha) ⟨rfl,rfl,rfl⟩)
        (same_div (same_quadratic ha hu) (same_square ⟨rfl,rfl,rfl⟩))))

end
end Section4Integration.Run2RectangleCap

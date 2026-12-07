import Section4Integration.Run2SignedCapTransfer
import Section4Integration.FirstCellSignedRational

/-! Sign-preserving interval arithmetic for an Abel sum. Each multiplication
uses all four corners; neither offset increments nor caps lose their sign. -/
namespace Section4Integration.Run34AbelBound
open ChenSections.LowerRowProof FirstCellSignedRational Run2SignedCapTransfer
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def SameData {x y : ℝ} (a : Bound x) (b : Bound y) : Prop :=
  a.lo = b.lo ∧ a.hi = b.hi ∧ a.valid = b.valid

theorem same_add {x y z w : ℝ} {a : Bound x} {b : Bound y}
    {c : Bound z} {d : Bound w} (h : SameData a b) (k : SameData c d) :
    SameData (a.add c) (b.add d) := by
  rcases h with ⟨h1,h2,h3⟩
  rcases k with ⟨k1,k2,k3⟩
  simp only [SameData, Bound.add, h1,h2,h3,k1,k2,k3,and_self]

theorem same_sub {x y z w : ℝ} {a : Bound x} {b : Bound y}
    {c : Bound z} {d : Bound w} (h : SameData a b) (k : SameData c d) :
    SameData (a.sub c) (b.sub d) := by
  rcases h with ⟨h1,h2,h3⟩
  rcases k with ⟨k1,k2,k3⟩
  simp only [SameData, Bound.sub, Bound.add, Bound.neg, h1,h2,h3,k1,k2,k3,and_self]

theorem same_mul {x y z w : ℝ} {a : Bound x} {b : Bound y}
    {c : Bound z} {d : Bound w} (h : SameData a b) (k : SameData c d) :
    SameData (a.mul c) (b.mul d) := by
  rcases h with ⟨h1,h2,h3⟩
  rcases k with ⟨k1,k2,k3⟩
  simp only [SameData, Bound.mul, h1,h2,h3,k1,k2,k3,and_self]

theorem same_round {x y : ℝ} {a : Bound x} {b : Bound y} (h : SameData a b) :
    SameData a.round b.round := by
  rcases h with ⟨h1,h2,h3⟩
  simp only [SameData, Bound.round,h1,h2,h3,and_self]

theorem same_sum {x y : ℕ → ℝ} {a : ∀ n, Bound (x n)} {b : ∀ n, Bound (y n)}
    (h : ∀ n, SameData (a n) (b n)) (n : ℕ) :
    SameData (sumBound a n) (sumBound b n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih => exact same_round (same_add ih (h n))

def abelBound {a c : ℕ → ℝ} (ab : ∀ n, Bound (a n))
    (cb : ∀ n, Bound (c n)) (n : ℕ) : Bound (cumulative a c n) :=
  (((ab 0).mul (cb 1)).add
    (sumBound (fun k => ((ab (k+1)).mul ((cb (k+2)).sub (cb (k+1)))).round) n)).round.transport
      (cumulative_abel a c n).symm

theorem same_abel {a c a' c' : ℕ → ℝ}
    {ab : ∀ n, Bound (a n)} {cb : ∀ n, Bound (c n)}
    {ab' : ∀ n, Bound (a' n)} {cb' : ∀ n, Bound (c' n)}
    (ha : ∀ n, SameData (ab n) (ab' n)) (hc : ∀ n, SameData (cb n) (cb' n))
    (n : ℕ) : SameData (abelBound ab cb n) (abelBound ab' cb' n) := by
  exact same_round (same_add (same_mul (ha 0) (hc 1))
    (same_sum (fun k => same_round (same_mul (ha (k+1)) (same_sub (hc (k+2)) (hc (k+1))))) n))

end
end Section4Integration.Run34AbelBound

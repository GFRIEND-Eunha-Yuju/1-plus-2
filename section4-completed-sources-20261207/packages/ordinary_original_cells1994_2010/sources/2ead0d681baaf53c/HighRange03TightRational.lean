import Mathlib

set_option autoImplicit false
set_option Elab.async false
namespace Section4Integration.HighRange03

noncomputable def tightRationalBin (q a g c : ℝ) : ℝ :=
  (((1+g/1000000000000)*(1+1/1000000000000)*
    ((1/a+1/(a+1))/2+1/1000000000000)) +
    q*(c/1000000000000000000000000)/a)/2

/-- Positive-denominator algebra for the exact per-bin integer certificate. -/
theorem tight_rational_middle_bound (q a g c u : ℝ) (ha : 0 < a)
    (h : (1000000000000+g)*(1000000000000+1)*
      ((2*a+1)*1000000000000+2*a*(a+1)) +
      (2*q)*c*1000000000000*(a+1) ≤
      4*u*1000000000000^2*a*(a+1)) :
    (((1+g/1000000000000)*(1+1/1000000000000)*
      ((1/a+1/(a+1))/2+1/1000000000000)) +
      q*(c/1000000000000000000000000)/a)/2 ≤ u/1000000000000 := by
  have ha1 : a+1 ≠ 0 := ne_of_gt (by linarith)
  have hd : 0 < 4*(1000000000000:ℝ)^3*a*(a+1) := by positivity
  have hid :
      (((1+g/1000000000000)*(1+1/1000000000000)*
        ((1/a+1/(a+1))/2+1/1000000000000)) +
        q*(c/1000000000000000000000000)/a)/2 =
      ((1000000000000+g)*(1000000000000+1)*
        ((2*a+1)*1000000000000+2*a*(a+1)) +
        (2*q)*c*1000000000000*(a+1))/(4*(1000000000000:ℝ)^3*a*(a+1)) := by
    field_simp
    <;> ring
  rw [hid, div_le_iff₀ hd]
  convert h using 1 <;> ring

end Section4Integration.HighRange03

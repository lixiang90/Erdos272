module

public import Erdos272.Graded.N400.GradeEndpoint

@[expose] public section
namespace JSP233.GradeCone
open GradeColumn
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- A sufficient test for positivity on the nonnegative orthant.
First complete the square in the left coordinate, then test the
remaining binary quadratic only in the first quadrant. -/
def Test {K : Type} [Field K] [LinearOrder K] (a b c d e f : K) : Prop :=
  let i := min d 0
  let j := min e 0
  let p := a*b-i^2
  let q := a*c-j^2
  let r := a*f-i*j
  0<a ∧ 0<p ∧ 0<q ∧ (0≤r ∨ r^2<p*q)

private theorem binary {a b d x y : ℝ} (pa : 0<a) (pb : 0<b)
    (ok : 0≤d ∨ d^2<a*b) (px : 0≤x) (py : 0≤y) (ne : 0<x+y) :
    0<a*x^2+b*y^2+2*d*x*y := by
  by_cases z : y=0
  · subst y
    have : 0<x := by linarith
    simpa using (show 0<a*x^2 by positivity)
  rcases ok with good|good
  · have : 0<y := lt_of_le_of_ne py (Ne.symm z)
    positivity
  have h := mul_pos (sub_pos.mpr good) (sq_pos_of_ne_zero z)
  apply pos_of_mul_pos_right _ pa.le
  linarith only [h,sq_nonneg (a*x+d*y)]

private theorem orthant {a b c d e f x y z : ℝ} (ok : Test a b c d e f)
    (px : 0≤x) (py : 0≤y) (pz : 0≤z) (ne : 0<x+y+z) :
    0<a*x^2+b*y^2+c*z^2+2*d*x*y+2*e*x*z+2*f*y*z := by
  obtain ⟨pa,p,q,r⟩ := ok
  by_cases positive : 0<y+z
  swap
  · have y0 : y=0 := by linarith
    have z0 : z=0 := by linarith
    have : 0<x := by linarith
    simpa [y0,z0] using
      (show 0<a*x^2 by positivity)
  have pair := binary p q r py pz positive
  have u := mul_le_mul_of_nonneg_left (min_le_left d 0) (show 0≤a*x*y by positivity)
  have v := mul_le_mul_of_nonneg_left (min_le_left e 0) (show 0≤a*x*z by positivity)
  apply pos_of_mul_pos_right _ pa.le
  linarith only [pair,u,v,sq_nonneg (a*x+min d 0*y+min e 0*z)]

/-- A point of the strip has three nonnegative coordinates
l, b, and n-l-b. This keeps the full width constraint in the test. -/
def Corner {K : Type} [Field K] [LinearOrder K] (g a h k u v : K) : Prop :=
  Test (g+a-u) (g+h-v) g (g-(u+v+k)/2) (g-u/2) (g-v/2)

theorem corner {n l b g a h k u v : ℝ} (np : 0<n) (lp : 0≤l) (bp : 0≤b)
    (size : l+b≤n) (test : Corner g a h k u v) :
    0<g*n^2+a*l^2+h*b^2-k*l*b-u*n*l-v*n*b := by
  have p := orthant test lp bp (sub_nonneg.mpr size) (by linarith)
  linarith only [p]

/-- The difference of a concave quadratic and a chord is nonnegative. -/
theorem arc {a b x : ℝ} (lo : a≤x) (hi : x≤b) (f : ℝ → ℝ)
    (left : 0<f a) (right : 0<f b) {q r s : ℝ}
    (qp : 0≤q) (shape : ∀ z, f z=s+r*z-q*z^2) : 0<f x := by
  rw [shape] at left right ⊢
  have h := mul_nonneg qp (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))
  rcases le_total (q*(a+b)) r with k|k
  · linarith only [left,h,mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr lo)]
  linarith only [right,h,mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr hi)]

end
end JSP233.GradeCone

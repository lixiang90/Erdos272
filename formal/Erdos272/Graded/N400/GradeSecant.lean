module

public import Erdos272.Graded.N400.GradeLoss

@[expose] public section
namespace JSP233.GradeBlank
open StarCompletion APClasses88404 GradeMass FirstSparseCut20258 Density41
open CenterFill
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000

variable {n m k h s q b f j a u z M d : ℕ} {F G : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

/-- In units of 4b, where b pays one missing endpoint pair.
The term subtracted here is the first-hit correction on j sites. -/
def wall (q b f m j : ℕ) := b*(q+1-j)^2+4*j*f-2*m*j*(j-1)

/-- On the interval 1 ≤ j ≤ u, the leading coefficient b-2m
is nonnegative. Compare the secant with the actual rectangle. -/
private theorem convex {v : ℕ} (cheap : 2*m≤b) (lo : 1≤j) (hi : j≤u) (top : u≤q)
    (cost : v+2*m*j*(j-1)≤b*(q+1-j)^2+4*j*f) :
    v≤max (b*q^2+4*f) (wall q b f m u) := by
  by_cases one : u=1
  · rw [show j=1 by omega] at cost
    simp only [Nat.add_sub_cancel,Nat.mul_one,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at cost
    exact cost.trans (le_max_left ..)
  let L := max (b*q^2+4*f) (wall q b f m u)
  have left : b*q^2+4*f≤L := le_max_left ..
  have right : b*(q+1-u)^2+4*u*f≤L+2*m*u*(u-1) := Nat.sub_le_iff_le_add.mp
    (show wall q b f m u≤L from le_max_right ..)
  have id : (u-j)*(b*q^2+4*f)+(j-1)*(b*(q+1-u)^2+4*u*f)+(u-1)*(2*m*j*(j-1)) =
      (u-1)*(b*(q+1-j)^2+4*j*f)+(j-1)*(2*m*u*(u-1))+
      (b-2*m)*(u-1)*(u-j)*(j-1) := by
    zify [hi,lo,cheap,show 1≤u by omega,show u≤q+1 by omega,show j≤q+1 by omega]
    ring
  apply Nat.le_of_mul_le_mul_left _ (show 0<u-1 by omega)
  change (u-1)*v≤(u-1)*L
  have comb : (u-j)*L+(j-1)*L=(u-1)*L := by rw [←add_mul,show u-j+(j-1)=u-1 by omega]
  have R := Nat.mul_le_mul_left (j-1) right
  rw [Nat.mul_add _ L] at R
  have A := Nat.mul_le_mul_left (u-j) left
  have B := Nat.mul_le_mul_left (u-1) cost
  rw [Nat.mul_add] at B
  omega

/-- The first length for which it may suffice to use just the
width cost is near z/f. The endpoint estimate works at any split. -/
def boundary (q f m z : ℕ) :=
  let i := z/f
  min q (if (i+1)*f≤z+i*(i+1)/2*m then i+1 else i)

def ceiling4 (q b f m z : ℕ) :=
  let u := boundary q f m z
  max (b*(q-u)^2+4*z) (max (b*q^2+4*f) (wall q b f m u))

private theorem ceiling_aux {y : ℕ} (cheap : 2*m≤b) (lo : 1≤j) (obs : y≤z)
    (box : 4*(a+M)≤(q+1-j)^2) (cost : y+j.choose 2*m≤j*f+M*b) :
    4*b*a+4*y≤ceiling4 q b f m z := by
  let u := boundary q f m z
  by_cases big : u<j
  · have rect := box.trans (Nat.pow_le_pow_left (show q+1-j≤q-u by omega) 2)
    apply le_trans _ (le_max_left ..)
    change 4*b*a+4*y≤b*(q-u)^2+4*z
    nlinarith only [Nat.mul_le_mul_left b rect,obs,Nat.zero_le (b*M)]
  apply le_trans _ (le_max_right ..)
  apply convex cheap lo (le_of_not_gt big) (show u≤q from min_le_left ..)
  have pair (i : ℕ) : 2*(i+1).choose 2=(i+1)*i := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show (i+1+1).choose 2=(i+1).choose 1+(i+1).choose 2 from Nat.choose_succ_succ (i+1) 1,
        Nat.choose_one_right]
      nlinarith only [ih]
  have choose : 2*j.choose 2=j*(j-1) := by
    simpa only [Nat.sub_add_cancel lo] using pair (j-1)
  nlinarith only [cost,Nat.mul_le_mul_left b box,congrArg (fun t => t*m) choose]

theorem weighted (hi : n≤720) (law : Legal (Ground n) F) (cut : Cut n F m c T)
    (pos : 0<d) (obs : mass F≤z) :
    4*allowance n*(StepAP F d).card+4*mass F≤ceiling4 ((n-1)/d+2) (allowance n) (hitFee n m) m z := by
  rcases (StepAP F d).eq_empty_or_nonempty with e|ne
  · rw [e,Finset.card_empty,Nat.mul_zero,Nat.zero_add]
    unfold ceiling4
    dsimp only
    exact le_trans (show 4*mass F≤4*z by omega) ((Nat.le_add_left ..).trans (le_max_left ..))
  obtain ⟨K,sub,Q,big,space,out⟩ := holes law pos ne
  have cheap : 2*m≤allowance n := by
    have h := cut.sparse
    unfold allowance
    split <;> omega
  exact ceiling_aux cheap big obs space (chargeExact hi law cut sub out)

end JSP233.GradeBlank

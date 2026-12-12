module

public import Erdos272.Counting.N2600.FrontierSurplus

@[expose] public section
namespace JSP233.ClippedLoss
open FrontierDensity208 LocalizedMiddle208 TotientRows208 CoprimeDensity52
open HarmonicAbel29
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def phi (t : ℕ) := ∑ i∈Finset.Icc 1 t, Nat.totient i

theorem lower {t : ℕ} (h : 2≤t) (hi : t≤720896) :
    3039/10000*(t:ℝ)^2-(61/200)*t+1 ≤ (phi t:ℝ) := by
  have start : Finset.Icc 1 t=insert 1 (Finset.Icc 2 t) := by
    ext i; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
  have a := (CovarianceWindow213.finite_frontiers hi).2.2 t le_rfl
  unfold Rho TotientTriangle at a
  unfold phi
  rw [start,Finset.sum_insert (by simp),Nat.totient_one,Nat.cast_add,Nat.cast_one]
  linarith only [a,sq_nonneg (t:ℝ)]

private theorem error {b : ℕ} (lo : 1≤b) :
    RowError b ≤ (b:ℝ)^2/32+b/5+1/2 := by
  have base : Harmonic 15≤333/100 := by
    unfold Harmonic
    rw [show Finset.Icc 1 15=({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset ℕ) by decide]
    norm_num
  have a := RootHeight20258.harmonic_tangent b 16 (by decide)
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at a
  have h : Harmonic b≤12/5+(b:ℝ)/16 := by linarith only [base,a]
  nlinarith only [row_error_identity lo,SimplexMoment57.actual_divisor_first_moment b,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) b)]

private theorem large {h b m : ℕ} (hl : 2≤h) (hhi : h≤720896)
    (lo : 20≤b) (bm : b≤m) (hi : m≤720896) :
    (h:ℝ)*b+h+m+(2/3)*b*((m:ℝ)-b)≤(phi h:ℝ)+phi m+(coprimeRectangle b h).card := by
  have mass := (CovarianceWindow213.finite_frontiers hi).1 b bm
  have est : (6078/10000)*(b:ℝ)-17/200≤TotientRows208.TotientMass b := by
    unfold Rho at mass
    linarith only [mass,Nat.cast_nonneg (α:=ℝ) b]
  have row := rectangle_row_lower b h
  have rect := mul_le_mul_of_nonneg_left est (Nat.cast_nonneg (α:=ℝ) h)
  have bl : (20:ℝ)≤b := by exact_mod_cast lo
  have left := sq_nonneg ((3039/5000)*(h:ℝ)-(1961/5000)*b-139/100)
  have right := sq_nonneg ((3039/5000)*(m:ℝ)-(2/3)*b-261/200)
  have grow := mul_nonneg (sub_nonneg.mpr bl) (Nat.cast_nonneg (α:=ℝ) b)
  nlinarith only [left,right,grow,bl,lower hl hhi,lower (by omega : 2≤m) hi,
    error (by omega : 1≤b),row,rect]

/- Minimize in m before the small check, so only h and b remain. -/
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ b∈Finset.Icc 6 19,
    let u := (2*b-1)/3
    ∀ h∈Finset.Icc 2 (u-1),
    48624*(h*b+h)+(200*u+261)^2 ≤
      48624*(phi h+(coprimeRectangle b h).card+u*b+1) := by decide +kernel

theorem room {h b m a : ℕ} (hl : 2≤h) (pos : 2≤a) (lo : 6≤b) (bm : b≤m) (hi : m≤720896)
    (cap : 3*(a+h-1)<2*b) :
    h*b+h+m+(a+h-1)*(m-b)≤phi h+phi m+(coprimeRectangle b h).card := by
  have cost {u : ℝ} (hu : ((a+h-1:ℕ):ℝ)≤u)
      (pay : (h:ℝ)*b+h+m+u*((m:ℝ)-b)≤(phi h:ℝ)+phi m+(coprimeRectangle b h).card) :
      h*b+h+m+(a+h-1)*(m-b)≤phi h+phi m+(coprimeRectangle b h).card := by
    rw [←Nat.cast_sub bm] at pay
    have z := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (m-b))
    exact_mod_cast (show (h:ℝ)*b+h+m+((a+h-1:ℕ):ℝ)*((m-b:ℕ):ℝ)≤
      (phi h:ℝ)+phi m+(coprimeRectangle b h).card by linarith only [pay,z])
  by_cases big : 20≤b
  · have capR : 3*((a+h-1:ℕ):ℝ)≤2*b := by exact_mod_cast cap.le
    exact cost (by linarith only [capR] : ((a+h-1:ℕ):ℝ)≤(2/3)*b) (large hl (by omega) big bm hi)
  let u := (2*b-1)/3
  have test := table b (Finset.mem_Icc.mpr (by omega)) h (Finset.mem_Icc.mpr (by omega))
  have check : 48624*((h:ℝ)*b+h)+(200*(u:ℝ)+261)^2 ≤
      48624*((phi h:ℝ)+(coprimeRectangle b h).card+(u:ℝ)*b+1) := by exact_mod_cast test
  apply cost (u:=(u:ℝ)) (by exact_mod_cast (show a+h-1≤u by dsimp only [u]; omega))
  nlinarith only [check,lower (by omega : 2≤m) hi,
    sq_nonneg ((3039/5000)*(m:ℝ)-u-261/200)]

#print axioms room
end
end JSP233.ClippedLoss

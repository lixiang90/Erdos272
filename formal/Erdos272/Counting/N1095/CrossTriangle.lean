module

public import Erdos272.Arithmetic.N1095.CrossMoment
public import Erdos272.Arithmetic.APInterval208
public import Erdos272.Counting.N1200.DescentTriangle

@[expose] public section
namespace JSP233.CrossTriangle
open DescentTriangle (translated complete flip gain)
open SymmetricSieve (diagonal)
open CrossMoment (weight)
open LocalizedMiddle208 MiddleJoint51 CoprimeDensity52 ResourceSymmetry56
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem elementary {a b : ℕ} (ab : a≤b) :
    ((UpperTriangle a b).card:ℝ)≤(((b:ℝ)-a)^2-((b:ℝ)-a))/2 := by
  have h := SymmetricSieve.bound ab (ps:=[]) (by simp) (by simp)
  change 2*(UpperTriangle a b).card+0 ≤ (b-a)*(b-a)-(b-a)+0 at h
  have bound : 2*(UpperTriangle a b).card+(b-a) ≤ (b-a)*(b-a) := by
    have := Nat.le_mul_self (b-a)
    omega
  have hr : 2*((UpperTriangle a b).card:ℝ)+((b-a:ℕ):ℝ) ≤ ((b-a:ℕ):ℝ)*((b-a:ℕ):ℝ) :=
    by exact_mod_cast bound
  rw [Nat.cast_sub ab] at hr
  linarith only [hr]

/-- Completing the square leaves an error strictly less than one.
Both the diagonal charge and the resource count are integers. -/
private theorem integral {C e : ℕ} (he : e≤1263) :
    (C:ℝ)*e-(coprimeRectangle C e).card-(UpperTriangle 0 e).card+(UpperTriangle 0 C).card <
      ((C:ℝ)^2-C)/2+1 := by
  have d := diagonal (he.trans (by decide))
  rcases le_total e C with ec|ce
  · have box := complete ec
    rw [flip e C] at box
    linarith only [elementary ec,box,d,sq_nonneg (2*(e:ℝ)-5),sq_nonneg (e:ℝ)]
  by_cases p : 0<C
  · have box := complete ce
    rw [ite_eq_left p] at box
    rw [ite_eq_left (p.trans_le ce)] at d
    have diff : (C:ℝ)≤e := by exact_mod_cast ce
    linarith only [elementary ce,box,d,diff,sq_nonneg (2*(e:ℝ)-5),sq_nonneg (e:ℝ)]
  have e0 : C=0 := by omega
  subst C
  have h : UpperTriangle 0 0=∅ := by ext p; simp only [mem_triangle,Finset.notMem_empty,iff_false]; omega
  rw [h,Finset.card_empty,Nat.cast_zero]
  linarith only [Nat.cast_nonneg (α:=ℝ) (coprimeRectangle 0 e).card,Nat.cast_nonneg (α:=ℝ) (UpperTriangle 0 e).card]

theorem plain {C e : ℕ} (he : e≤1263) (hc : C≤790) :
    (C:ℝ)*e-(coprimeRectangle C e).card-(UpperTriangle 0 e).card ≤
      (weight C:ℝ)-(UpperTriangle 0 C).card := by
  let X := C*e+(UpperTriangle 0 C).card
  let Y := (coprimeRectangle C e).card+(UpperTriangle 0 e).card
  have floor : 10000*X≤4316*(C*C)+2700*C+10000*Y := by
    dsimp only [X,Y]
    exact_mod_cast (show 10000*((C:ℝ)*e+(UpperTriangle 0 C).card)≤4316*((C:ℝ)*C)+2700*C+
      10000*((coprimeRectangle C e).card+(UpperTriangle 0 e).card:ℝ) by
      linarith only [SymmetricSieve.row hc (he.trans (by decide))])
  have quad : C*(C-1)+C=C*C := by
    have := Nat.mul_sub C C 1
    rw [Nat.mul_one] at this
    have := Nat.le_mul_self C
    omega
  have eq : 2*(C.choose 2)+C=C*C := APInterval208.choose_two_twice C
  have up : X<C.choose 2+Y+1 := by
    have r : 2*(C.choose 2:ℝ)+C=(C:ℝ)*C := by exact_mod_cast eq
    dsimp only [X,Y]
    exact_mod_cast (show (C:ℝ)*e+(UpperTriangle 0 C).card <
      (C.choose 2:ℝ)+((coprimeRectangle C e).card+(UpperTriangle 0 e).card:ℝ)+1 by
      linarith only [integral (C:=C) he,r])
  have paid : X≤weight C+Y := by unfold weight; omega
  have real : (C:ℝ)*e+(UpperTriangle 0 C).card ≤
      (weight C:ℝ)+((coprimeRectangle C e).card+(UpperTriangle 0 e).card:ℝ) := by
    dsimp only [X,Y] at paid
    exact_mod_cast paid
  linarith only [real]

private theorem minimum (C : ℕ) : (32/100)*(C:ℝ)^2-C/2-1 ≤ (weight C:ℝ) := by
  have q : C*(C-1)+C=C*C := by
    have := Nat.mul_sub C C 1
    rw [Nat.mul_one] at this
    have := Nat.le_mul_self C
    omega
  have h : 10000*(C*(C-1)/2)+5000*C=5000*(C*C) := by
    have u := APInterval208.choose_two_twice C
    rw [Nat.choose_two_right] at u
    omega
  have p : 3200*(C*C) ≤ 10000*weight C+5000*C+10000 := by unfold weight; omega
  have r : 3200*((C:ℝ)*C) ≤ 10000*(weight C:ℝ)+5000*C+10000 := by exact_mod_cast p
  linarith only [r]

theorem row {C a e : ℕ} (le : a≤e) (he : e≤1263) (hc : C≤790) :
    (C:ℝ)*e-(coprimeRectangle C e).card-(UpperTriangle 0 e).card-C*(a:ℝ) ≤
      (weight C:ℝ)-(UpperTriangle 0 C).card-gain C a := by
  unfold gain
  rcases le_total a C with ac|ca
  · have p := mul_nonneg (sub_nonneg.mpr (show (a:ℝ)≤C by exact_mod_cast ac)) (Nat.cast_nonneg (α:=ℝ) a)
    linarith only [plain he hc,p,sq_nonneg (a:ℝ),Nat.cast_nonneg (α:=ℝ) a]
  have ce := ca.trans le
  have box := complete ce
  have cut := translated ce he
  have d := diagonal (he.trans (by decide))
  have u : 0≤(e:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast le)
  have v : 0≤(a:ℝ)-C := sub_nonneg.mpr (by exact_mod_cast ca)
  have x : 0≤(if 0<C then (1:ℝ) else 0) := by split <;> norm_num
  have y : (if 0<e then (1:ℝ) else 0)≤1 := by split <;> norm_num
  by_cases pos : 0<C
  · rw [ite_eq_left pos] at box
    linarith only [minimum C,d,box,cut,y,mul_nonneg u v,mul_nonneg u (Nat.cast_nonneg (α:=ℝ) a),
      sq_nonneg ((e:ℝ)-a-1),sq_nonneg ((e:ℝ)-a),sq_nonneg (a:ℝ),u]
  rw [show C=0 by omega]
  simpa [weight,gain] using (DescentTriangle.row (C:=0) le he (by decide))

#print axioms plain
#print axioms row
end
end JSP233.CrossTriangle

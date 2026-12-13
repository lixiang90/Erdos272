module

public import Erdos272.Arithmetic.N1050.CrowdedMoment
public import Erdos272.Counting.N1050.CrowdedSieve
public import Erdos272.Counting.N1095.CrossTriangle
public import Erdos272.Arithmetic.FrontierCheck209
public import Erdos272.Arithmetic.APInterval208
public import Erdos272.Counting.N1200.DescentTriangle

@[expose] public section
namespace JSP233.CrowdedTriangle
open DescentTriangle (translated complete flip gain)
open SymmetricSieve (diagonal)
open CrowdedMoment (weight)
open LocalizedMiddle208 MiddleJoint51 CoprimeDensity52 ResourceSymmetry56
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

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

open FrontierCheck209 SourceLookupData208 SourceLookupFast208
open CrowdedSieve (singles doubles twice)

private def ps : List ℕ := [2,3,5]
private def test (c e : ℕ) : Bool :=
  decide (2*c*e+twice (c-e)+doubles e c ps ≤
    2*(weight c+2*triangle phi e+(if 0<e then 1 else 0))+singles e c ps)

/-- Only the short rows need the exact residues. Beyond the square
the ordinary area bound and the diagonal already suffice. -/
private theorem short {C e : ℕ} (ec : e≤C) (small : C≤96) :
    C*e+(UpperTriangle e C).card≤weight C+2*(UpperTriangle 0 e).card+(if 0<e then 1 else 0) := by
  have ok : (List.range 97).all (fun c => (List.range (c+1)).all (test c))=true := by decide +kernel
  have check := List.all_eq_true.mp (List.all_eq_true.mp ok C (List.mem_range.mpr (by omega)))
    e (List.mem_range.mpr (by omega))
  unfold test at check
  have fee := of_decide_eq_true check
  have h := CrowdedSieve.bound ec (ps:=ps) (by decide) (by decide)
  have eq : triangle phi e=TotientTriangle e := by
    rw [triangle_eq_sum,TotientTriangle]
    apply Finset.sum_congr rfl
    intro i hi
    apply phi_correct
    exact (Finset.mem_Icc.mp hi).2.trans (ec.trans (small.trans (by decide)))
  rw [actual_triangle_totient,←eq]
  rw [Nat.mul_assoc] at fee
  omega

theorem plain {C e : ℕ} (he : e≤1263) (hc : C≤790) :
    (C:ℝ)*e-(coprimeRectangle C e).card-(UpperTriangle 0 e).card ≤
      (weight C:ℝ)-(UpperTriangle 0 C).card := by
  by_cases small : C≤96
  swap
  · rw [weight,ite_eq_right small]
    exact CrossTriangle.plain he hc
  rcases le_or_gt e C with ec|ce
  · have box := complete ec
    rw [flip e C] at box
    have cost : (C:ℝ)*e+(UpperTriangle e C).card≤weight C+2*((UpperTriangle 0 e).card:ℝ)+
        (if 0<e then (1:ℝ) else 0) := by
      have k := short ec small
      split_ifs at k ⊢ <;> exact_mod_cast k
    linarith only [box,cost]
  have p : 0<e := by omega
  have ce := ce.le
  have d := diagonal (he.trans (by decide))
  rw [ite_eq_left p] at d
  have box := complete ce
  by_cases cp : 0<C
  swap
  · have h : UpperTriangle 0 0=∅ := by ext p; simp only [mem_triangle,Finset.notMem_empty,iff_false]; omega
    rw [show C=0 by omega,h,Finset.card_empty,Nat.cast_zero]
    linarith only [Nat.cast_nonneg (α:=ℝ) (weight 0),Nat.cast_nonneg (α:=ℝ) (coprimeRectangle 0 e).card,
      Nat.cast_nonneg (α:=ℝ) (UpperTriangle 0 e).card]
  rw [ite_eq_left cp] at box
  have diff : (C:ℝ)≤e := by exact_mod_cast ce
  have fee : (C:ℝ)*e+(UpperTriangle 0 C).card <
      (weight C:ℝ)+((coprimeRectangle C e).card+(UpperTriangle 0 e).card:ℝ)+1 := by
    have h : 39213*((C:ℝ)*C)<100000*((weight C:ℝ)+1) := by exact_mod_cast CrowdedMoment.baseline small
    linarith only [elementary ce,box,d,h,diff,sq_nonneg ((e:ℝ)-C),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (sub_nonneg.mpr diff)]
  have lim : C*e+(UpperTriangle 0 C).card < weight C+((coprimeRectangle C e).card+(UpperTriangle 0 e).card)+1 :=
    by exact_mod_cast fee
  have paid : (C:ℝ)*e+(UpperTriangle 0 C).card≤
      (weight C:ℝ)+((coprimeRectangle C e).card+(UpperTriangle 0 e).card:ℝ) :=
    by exact_mod_cast Nat.le_of_lt_succ lim
  linarith only [paid]

private theorem minimum (C : ℕ) (small : C≤96) : (32/100)*(C:ℝ)^2-C/2-1 ≤ (weight C:ℝ) := by
  have h : 39213*((C:ℝ)*C)<100000*((weight C:ℝ)+1) := by exact_mod_cast CrowdedMoment.baseline small
  linarith only [h,sq_nonneg (C:ℝ),Nat.cast_nonneg (α:=ℝ) C]

theorem row {C a e : ℕ} (le : a≤e) (he : e≤1263) (hc : C≤790) :
    (C:ℝ)*e-(coprimeRectangle C e).card-(UpperTriangle 0 e).card-C*(a:ℝ) ≤
      (weight C:ℝ)-(UpperTriangle 0 C).card-gain C a := by
  by_cases small : C≤96
  swap
  · rw [weight,ite_eq_right small]
    exact CrossTriangle.row le he hc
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
    linarith only [minimum C small,d,box,cut,y,mul_nonneg u v,mul_nonneg u (Nat.cast_nonneg (α:=ℝ) a),
      sq_nonneg ((e:ℝ)-a-1),sq_nonneg ((e:ℝ)-a),sq_nonneg (a:ℝ),u]
  rw [show C=0 by omega]
  simpa [weight,gain] using (DescentTriangle.row (C:=0) le he (by decide))

#print axioms plain
#print axioms row
end
end JSP233.CrowdedTriangle

module

public import Erdos272.Graded.N294.GradeSquareFill
import all Erdos272.Graded.N400.GradeChargeAP
import all Erdos272.Graded.N400.GradeOffset
import all Erdos272.Certificates.N699.CenterPrice

@[expose] public section
namespace JSP233.GradeSquare
open StarCompletion PrivatePairExistence APGeometry APShadowCapacity16858 IntrinsicTriples208
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open CenterFill GradeBlank UnitShadowGeometry291012
open Width1360Window (lower)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private theorem primePlus {b d k h p j : ℕ} {F : Finset (Finset ℤ)}
    (hb : 1≤b) (hd : d∈steps) (legal : Legal (Ground b) F) (hp : p+(b+1)/2≤h)
    (done : Filled F b k j) (long : ∀ S∈StepAP F d,k<S.card) :
    6000000*((h:ℝ)*(StepAP F d).card-(beta d:ℝ)*(APShadow (StepAP F d)).card+(saved F b k h d:ℝ))+
      (if d=1 then 6000000*((h-p:ℕ):ℝ)*j else 0) ≤
      (bill (b-1) k h p d:ℝ)+(if d=1 then 6000000*(p:ℝ)*(StepAP F 1).card else 0) := by
  have old := GradeBlank.prime hb hd legal hp long
  by_cases one : d=1
  swap
  · simpa only [ite_eq_right one,add_zero] using old
  subst d
  simp only [ite_true,saved,rate,Nat.zero_mul,Nat.cast_zero,add_zero]
  rcases done with rfl|⟨y,pos,shadow,count⟩
  · simpa only [ite_true,saved,rate,Nat.zero_mul,Nat.cast_zero,add_zero,mul_zero] using old
  have ha : 0≤(beta 1:ℝ) := by exact_mod_cast (beta_range hd).1.le
  have hu : (beta 1:ℝ)≤1 := by exact_mod_cast (beta_range hd).2
  have hw := Nat.cast_nonneg (α:=ℝ) (b-1)
  have spread : ((b-1:ℕ):ℝ)≤2*((h-p:ℕ):ℝ) := by exact_mod_cast (show b-1≤2*(h-p) by omega)
  have coef : 831928/1000000≤(beta 1:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : (831928/1000000:ℚ)≤beta 1)
    push_cast at h
    exact h
  have lim := principal (k:=k) (t:=((StepAP F 1).card:ℝ)+j) coef pos spread (.inl count)
  have eq : (h:ℝ)=((h-p:ℕ):ℝ)+p := by exact_mod_cast (show h=h-p+p by omega)
  have space := CenterFill.room (b-1) k h p 1
  rw [Width1360Window.bill,refund,ite_eq_left rfl,ite_eq_left rfl] at space
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at space
  conv => lhs; lhs; rw [eq]
  linarith only [space,lim,mul_le_mul_of_nonneg_left shadow ha,mul_le_mul_of_nonneg_right hu hw]

private theorem retainedPlus {x b k h p j : ℕ} {F : Finset (Finset ℤ)}
    (small : 1≤x) (xb : x≤b) (actual : Legal (Ground x) F)
    (hb : 62≤b) (legal : Legal (Ground b) F) (hp : p+(b+1)/2≤h)
    (done : Filled F b k j) (long : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → k<S.card) :
    6000000*((h-p)*j+h*(∑ d∈steps,(StepAP F d).card)+(∑ d∈steps,saved F b k h d)+(∑ S∈F,(Pool S).card))+
      6000000*b.choose 3 ≤ base b k h p+6000000*p*(StepAP F 1).card+6000000*x.choose 3 := by
  have hb1 : 1≤b := by omega
  have hb2 : 2≤b := by omega
  have one : 1∈steps := List.mem_toFinset.mpr (by decide)
  have aggregate := Finset.sum_le_sum (s:=steps) (fun d hd =>
    primePlus hb1 hd legal hp done (fun S hs => long (subset F d hs) (card_two hs)))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_ite_eq',ite_eq_left one,Finset.sum_ite_eq',ite_eq_left one] at aggregate
  have cap := (Rat.cast_le (K:=ℝ)).mpr (actual_capacity small actual)
  have up : (x:ℝ)-1≤(b:ℝ)-1 := sub_le_sub_right (by exact_mod_cast xb) 1
  have sq := pow_le_pow_left₀ (sub_nonneg.mpr (show (1:ℝ)≤x by exact_mod_cast small)) up 2
  push_cast at cap
  apply (Nat.cast_le (α:=ℝ)).mp
  unfold base
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sum,Nat.cast_sub hb1,
    Nat.cast_sub hb2,Nat.cast_one,Nat.cast_ofNat]
  rw [APResidual208.cast_choose_three b]
  linarith only [aggregate,cap,up,sq]

theorem shadowPlus {x n k h p j : ℕ} {F : Finset (Finset ℤ)} (small : 1≤x) (xn : x≤n) (actual : Legal (Ground x) F)
    (lo : 62≤n) (law : Legal (Ground n) F) (hp : p+(n+1)/2≤h)
    (done : Filled F n k j) (long : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → k<S.card) :
    6000000*((h-p)*j+h*F.card+(∑ S∈F,(Pool S).card)+(∑ d∈Finset.Icc 1 (n-1),saved F n k h d))+
      6000000*n.choose 3 ≤ grid n k h p+6000000*(h*(CrookedMembers F).card+p*(StepAP F 1).card)+
        6000000*x.choose 3 := by
  have cap := retainedPlus small xn actual lo law hp done long
  have total := Nat.mul_le_mul_left 6000000 (GradeBlank.outside lo law long h)
  have split : (F.filter IsAP).card+(CrookedMembers F).card=F.card := Finset.card_filter_add_card_filter_not _
  rw [←split,←Finset.sum_sdiff (f:=saved F n k h) (steps_in_ground lo),grid]
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.mul_one] at total cap ⊢
  omega

end JSP233.GradeSquare

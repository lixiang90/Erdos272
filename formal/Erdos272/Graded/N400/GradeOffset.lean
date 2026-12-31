module

public import Erdos272.Graded.N400.GradeWidth
import all Erdos272.Certificates.N699.CenterPrice

@[expose] public section
namespace JSP233.GradeBlank
open StarCompletion PrivatePairExistence APGeometry APShadowCapacity16858 IntrinsicTriples208
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open CenterFill
open Width1360Window (lower)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Retain the unused part of the length bound. The width portion on
a selected prime stride has already been spent on its shadow. -/
def rate (n h d : ℕ) := if d=1 then 0 else if d∈steps then h-(n-1)/d else h

noncomputable def saved (F : Finset (Finset ℤ)) (n k h d : ℕ) :=
  rate n h d*(tail ((n-1)/d) k-(StepAP F d).card)

private theorem prime {b d k h p : ℕ} {F : Finset (Finset ℤ)}
    (hb : 1≤b) (hd : d∈steps) (legal : Legal (Ground b) F) (hp : p+(b+1)/2≤h)
    (long : ∀ S∈StepAP F d,k<S.card) :
    6000000*((h:ℝ)*(StepAP F d).card-(beta d:ℝ)*(APShadow (StepAP F d)).card+(saved F b k h d:ℝ)) ≤
      (bill (b-1) k h p d:ℝ)+(if d=1 then 6000000*(p:ℝ)*(StepAP F 1).card else 0) := by
  by_cases one : d=1
  · simpa only [saved,rate,ite_eq_left one,Nat.zero_mul,Nat.cast_zero,add_zero] using
      CenterFill.charge hb hd legal hp long
  obtain ⟨f⟩ := frame_nonempty hb (positive hd) legal
  let w := (b-1)/d
  have size : f.size-1≤w := by
    have hr : (d:ℝ)*((f.size-1:ℕ):ℝ)≤((b-1:ℕ):ℝ) := by
      simpa only [Nat.cast_sub f.size_positive,Nat.cast_sub hb,Nat.cast_one] using f.span
    have hs : d*(f.size-1)≤b-1 := by exact_mod_cast hr
    exact (Nat.le_div_iff_mul_le (positive hd)).mpr (by rwa [Nat.mul_comm])
  have ha : 0≤(beta d:ℝ) := by exact_mod_cast (beta_range hd).1.le
  have hu : (beta d:ℝ)≤1 := by exact_mod_cast (beta_range hd).2
  have hw := Nat.cast_nonneg (α:=ℝ) w
  have space := CenterFill.room (b-1) k h p d
  obtain ⟨y,pos,side,shadow,count⟩ := frame (s:=gap w k) f (positive hd) size long (by
    unfold gap; split
    · right; exact ⟨by omega,rfl⟩
    · exact .inl rfl)
  have lim := secondary (t:=((StepAP F d).card:ℝ)) hu pos side (by
    rcases count with a|⟨a,b,c⟩
    · exact .inl a
    · exact .inr ⟨a,by exact_mod_cast b,c⟩)
  have factor : (lower d:ℝ)≤1000000*(beta d:ℝ) := by
    have h := (by decide +kernel : ∀ i∈PairError20258.steps,
      (lower i:ℚ)≤1000000*beta i) d (List.mem_toFinset.mp hd)
    exact_mod_cast h
  have safe : lower d≤1500000 := by
    exact (by decide +kernel : ∀ i∈PairError20258.steps,lower i≤1500000) d (List.mem_toFinset.mp hd)
  have used := ProgressionTail20258.actual_step_tail hb (positive hd) legal long
  have extra : ((h-w:ℕ):ℝ)*(StepAP F d).card+(saved F b k h d:ℝ)=((h-w:ℕ):ℝ)*tail w k := by
    unfold saved rate
    rw [ite_eq_right one,ite_eq_left hd]
    exact_mod_cast (by rw [←Nat.mul_add,Nat.add_sub_of_le used] :
      (h-w)*(StepAP F d).card+(h-w)*(tail w k-(StepAP F d).card)=(h-w)*tail w k)
  have height : (h:ℝ)≤w+((h-w:ℕ):ℝ) := by exact_mod_cast (show h≤w+(h-w) by omega)
  rw [ite_eq_right one,add_zero]
  rw [Width1360Window.bill,refund,ite_eq_right one,ite_eq_right one] at space
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub safe,Nat.cast_ofNat] at space
  linarith only [space,lim,mul_le_mul_of_nonneg_left shadow ha,mul_le_mul_of_nonneg_right hu hw,
    mul_le_mul_of_nonneg_right factor (pow_nonneg hw 3),extra,
    mul_le_mul_of_nonneg_right height (Nat.cast_nonneg (α:=ℝ) (StepAP F d).card)]

/-- Price each stride on the enlarged ground b. All triple shadows
still lie in the original ground x, so its cubic capacity suffices. -/
theorem retained {x b k h p : ℕ} {F : Finset (Finset ℤ)}
    (small : 1≤x) (xb : x≤b) (actual : Legal (Ground x) F)
    (hb : 62≤b) (legal : Legal (Ground b) F) (hp : p+(b+1)/2≤h)
    (long : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → k<S.card) :
    6000000*(h*(∑ d∈steps,(StepAP F d).card)+(∑ d∈steps,saved F b k h d)+(∑ S∈F,(Pool S).card))+
      6000000*b.choose 3 ≤ base b k h p+6000000*p*(StepAP F 1).card+6000000*x.choose 3 := by
  have hb1 : 1≤b := by omega
  have hb2 : 2≤b := by omega
  have one : 1∈steps := List.mem_toFinset.mpr (by decide)
  have aggregate := Finset.sum_le_sum (s:=steps) (fun d hd =>
    prime hb1 hd legal hp (fun S hs => long (subset F d hs) (card_two hs)))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_ite_eq',ite_eq_left one] at aggregate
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

end JSP233.GradeBlank

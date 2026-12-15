module

public import Erdos272.Arithmetic.N699.CenterCubic
public import Erdos272.Geometry.N699.CenterFrame

@[expose] public section
namespace JSP233.CenterFill
open StarCompletion APShadowCapacity16858 IntrinsicTriples208
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open Width1360Window (lower)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000

def refund (n k h p d : ℕ) :=
  if d=1 then (h-p)*core n k else (n/d)*gap (n/d) k

def bill (n k h p d : ℕ) :=
  Width1360Window.bill n k h p d - 6000000*refund n k h p d

private theorem room (n k h p d : ℕ) :
    (Width1360Window.bill n k h p d:ℝ) ≤ (bill n k h p d:ℝ)+6000000*refund n k h p d := by
  exact_mod_cast (by unfold bill;omega : Width1360Window.bill n k h p d≤bill n k h p d+6000000*refund n k h p d)

theorem charge {b d k h p : ℕ} {F : Finset (Finset ℤ)}
    (hb : 1≤b) (hd : d∈steps) (legal : Legal (Ground b) F) (hp : p+(b+1)/2≤h)
    (long : ∀ S∈StepAP F d,k<S.card) :
    6000000*((h:ℝ)*(StepAP F d).card-(beta d:ℝ)*(APShadow (StepAP F d)).card) ≤
      (bill (b-1) k h p d:ℝ)+(if d=1 then 6000000*(p:ℝ)*(StepAP F 1).card else 0) := by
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
  have space := room (b-1) k h p d
  by_cases one : d=1
  · subst d
    have span : (w:ℝ)≤2*((h-p:ℕ):ℝ) := by
      exact_mod_cast (show w≤2*(h-p) by unfold w;rw [Nat.div_one];omega)
    have coef : 831928/1000000≤(beta 1:ℝ) := by
      have h := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : (831928/1000000:ℚ)≤beta 1)
      push_cast at h
      exact h
    obtain ⟨y,pos,_,shadow,count⟩ := frame (s:=core w k) f (positive hd) size long (by
      unfold core; split
      · right; exact ⟨by omega,rfl⟩
      · exact .inl rfl)
    have lim := principal (t:=((StepAP F 1).card:ℝ)) coef pos span (by
      rcases count with a|⟨a,b,c⟩
      · exact .inl a
      · exact .inr ⟨a,by exact_mod_cast b,c⟩)
    have eq : (h:ℝ)=((h-p:ℕ):ℝ)+p := by exact_mod_cast (show h=h-p+p by omega)
    have n : b-1=w := (Nat.div_one (b-1)).symm
    rw [Width1360Window.bill,refund,ite_eq_left rfl,ite_eq_left rfl] at space
    rw [ite_eq_left rfl]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at space
    rw [n] at space ⊢
    conv => lhs; rw [eq]
    linarith only [space,lim,mul_le_mul_of_nonneg_left shadow ha,mul_le_mul_of_nonneg_right hu hw]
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
  have extra : ((h-w:ℕ):ℝ)*(StepAP F d).card ≤ ((h-w:ℕ):ℝ)*tail w k := by
    exact_mod_cast Nat.mul_le_mul_left (h-w) (ProgressionTail20258.actual_step_tail hb (positive hd) legal long)
  have height : (h:ℝ)≤w+((h-w:ℕ):ℝ) := by exact_mod_cast (show h≤w+(h-w) by omega)
  rw [ite_eq_right one,add_zero]
  rw [Width1360Window.bill,refund,ite_eq_right one,ite_eq_right one] at space
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub safe,Nat.cast_ofNat] at space
  linarith only [space,lim,mul_le_mul_of_nonneg_left shadow ha,mul_le_mul_of_nonneg_right hu hw,
    mul_le_mul_of_nonneg_right factor (pow_nonneg hw 3),extra,
    mul_le_mul_of_nonneg_right height (Nat.cast_nonneg (α:=ℝ) (StepAP F d).card)]

#print axioms charge
end JSP233.CenterFill

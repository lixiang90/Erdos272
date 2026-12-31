module

public import Erdos272.Graded.N365.GradeBelowTable
public import Erdos272.Graded.N400.GradeTransversal
public import Erdos272.Graded.N400.GradeMixed

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence IntrinsicTriples208 SparseSmall39
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open CenterFill (fits grid)
open APShadowCapacity16858
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem shadow {n h k p : ℕ} {G : Finset (Finset ℤ)} (lo : 62≤n)
    (law : Legal (Ground n) G) (rate : p+(n+1)/2≤h)
    (long : ∀ d, ∀ S∈StepAP G d, k<S.card) :
    6000000*(h*(∑ d∈steps,(StepAP G d).card)+(∑ S∈G,(Pool S).card)) ≤
      CenterFill.base n k h p+6000000*p*(StepAP G 1).card := by
  have first : 1≤n := by omega
  have second : 2≤n := by omega
  have one : 1∈steps := List.mem_toFinset.mpr (by decide)
  have paid := Finset.sum_le_sum (s:=steps) (fun d hd =>
    CenterFill.charge first hd law rate (long d))
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_ite_eq',ite_eq_left one] at paid
  have cap := (Rat.cast_le (K:=ℝ)).mpr (ResidueCapacity20258.actual_capacity first law)
  push_cast at cap
  rw [APResidual208.cast_choose_three] at cap
  apply (Nat.cast_le (α:=ℝ)).mp
  unfold CenterFill.base
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sum,Nat.cast_sub first,
    Nat.cast_sub second,Nat.cast_one,Nat.cast_ofNat]
  linarith only [paid,cap]

variable {N s d h : ℕ} {c : ℤ} {F : Finset (Finset ℤ)} {T : Finset ℤ}

private theorem combine {ap count r e w z a b f u v : ℕ}
    (split : ap+count=f) (cover : ap≤a+b) (bound : a≤r)
    (aps : b≤1+e+w) (cost : 6000000*(h*e+z)≤u+v)
    (fee : s≤z) : 6000000*(h*f+s)≤u+6000000*h*(1+w)+v+6000000*h*(count+r) := by
  have pay := Nat.mul_le_mul_left (6000000*h) (show f≤1+e+w+count+r by omega)
  have saved := Nat.mul_le_mul_left 6000000 fee
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.mul_one] at cost pay ⊢
  omega

/-- Remove just the short APs. This retains the entire pool of private triples
from crooked sets, including those shorter than the AP cutoff. -/
theorem trim {p : ℕ} (lo : 62≤N) (law : Legal (Ground N) F) (hp : p+(N+1)/2≤h)
    (small : ∀ S∈F,S.card≤d → c∈S) (mem : T∈F) (out : c∉T) :
    6000000*(h*F.card+GradeFresh.used (CrookedMembers F)) ≤
      grid N d h p+6000000*p*(StepAP F 1).card+
       6000000*h*((CrookedMembers F).card+T.card*(∑ i∈Finset.range (d+1),i.choose 2)) := by
  let A := (F.filter IsAP).filter fun S => S.card≤d
  let G := F\A
  have inc : A⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have bound : A.card≤T.card*(∑ i∈Finset.range (d+1),i.choose 2) := by
    apply GradeWindow.short_lines out
    intro S hs
    obtain ⟨ap,sz⟩ := Finset.mem_filter.mp hs
    have key := small S (inc hs) sz
    exact ⟨(Finset.mem_filter.mp ap).2,key,sz,isAP_nonempty (law.2 S (inc hs) T mem
      (by rintro rfl; exact out key))⟩
  have sub : G⊆F := Finset.sdiff_subset
  have legal : Legal (Ground N) G :=
    ⟨fun S hs => law.1 S (sub hs),fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩
  have long (x) (S) (hs : S∈StepAP G x) : d<S.card := by
    have inG := subset G x hs
    exact lt_of_not_ge fun sz => (Finset.mem_sdiff.mp inG).2
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub inG,is_ap hs⟩,sz⟩)
  have width := steps_in_ground lo
  have aps := actual_AP_partition (k:=d) (by omega) legal steps width (fun x _ => long x)
  rw [←compact_tail_eq (a:=40) (by omega) width] at aps
  have split : (F.filter IsAP).card+(CrookedMembers F).card=F.card :=
    Finset.card_filter_add_card_filter_not _
  have cover : F.filter IsAP⊆A∪G.filter IsAP := by
    intro S hs
    by_cases e : S∈A
    · exact Finset.mem_union_left _ e
    obtain ⟨mem,ap⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem,e⟩,ap⟩)
  have keeps : CrookedMembers F⊆G := by
    intro S hs
    obtain ⟨hf,notap⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_sdiff.mpr ⟨hf,fun e =>
      notap (Finset.mem_filter.mp (Finset.mem_filter.mp e).1).2⟩
  have keep : StepAP G 1⊆StepAP F 1 := Finset.filter_subset_filter _ sub
  have cost := (shadow lo legal hp long).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card keep)) _)
  have fee := Finset.sum_le_sum_of_subset (f:=fun S => (Pool S).card) keeps
  unfold grid GradeFresh.used
  apply combine split ((Finset.card_le_card cover).trans (Finset.card_union_le ..)) bound _ cost fee
  omega

/-- Keep the excess of each crooked omitter over h available for later estimates. -/
theorem budget (lo : 62≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (hp : (N+1)/2≤h) (small : ∀ S∈F,S.card≤d → c∈S)
    (mem : T∈F) (out : c∉T) (cost : ∀ S∈GradeFresh.crooked F c, s≤(Pool S).card) :
    6000000*(h*B N+s*(GradeFresh.crooked F c).card) <
      grid N d h 0+6000000*(h*(GradeFresh.crooked F c).card+
      (h-1)*DegreeBudget N T.card+h*(T.card*(∑ i∈Finset.range (d+1),i.choose 2))) := by
  let C := CrookedMembers F
  let R := C.filter fun S => c∈S
  have part : R.card+(GradeFresh.crooked F c).card=C.card := by
    rw [show GradeFresh.crooked F c=C.filter (fun S => c∉S) by
      ext S; simp only [GradeFresh.crooked,Avoiders,C,CrookedMembers,Finset.mem_filter]; tauto]
    exact Finset.card_filter_add_card_filter_not _
  have each (S) (hs : S∈C) : (if c∈S then 1 else s)≤(Pool S).card := by
    obtain ⟨m,cr⟩ := Finset.mem_filter.mp hs
    split
    · exact GradeAvoiders.one_triple (by omega : N≤2^18) (law.1 S m) cr
        (SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) m)
    next miss => exact cost S (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,miss⟩,cr⟩)
  have base := Finset.sum_le_sum each
  rw [Finset.sum_ite] at base
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at base
  have off : (C.filter fun S => c∉S).card=(GradeFresh.crooked F c).card := by
    have e : R.card+(C.filter fun S => c∉S).card=C.card := Finset.card_filter_add_card_filter_not _
    omega
  rw [off,Nat.mul_comm _ s] at base
  have bill := trim lo law (show 0+(N+1)/2≤h by omega) small mem out
  rw [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at bill
  have cap : R.card≤DegreeBudget N T.card := MixedOmitter20258.actual_degree law mem out
  have limit := Nat.mul_le_mul_left (h-1) cap
  have one : (h-1)*R.card+R.card=h*R.card := by
    rw [←Nat.succ_mul, show (h-1).succ=h by omega]
  have force := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<h)
  unfold GradeFresh.used at bill
  change 6000000*(h*F.card+∑ S∈C,(Pool S).card) ≤ grid N d h 0+6000000*h*(C.card+_) at bill
  rw [←part] at bill
  simp only [Nat.mul_add,Nat.mul_assoc] at bill ⊢
  change R.card+_≤_ at base
  omega

end JSP233.GradeBelow

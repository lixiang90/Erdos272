module

public import Erdos272.Graded.N400.GradeOffset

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

variable {n k h p : ℕ} {F : Finset (Finset ℤ)}

private theorem outside (lo : 62≤n) (law : Legal (Ground n) F)
    (long : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → k<S.card) (h : ℕ) :
    h*(F.filter IsAP).card+(∑ d∈Finset.Icc 1 (n-1)\steps,saved F n k h d)≤
    h*(1+(∑ d∈steps,(StepAP F d).card)+compactTail (n-1) k 40 steps) := by
  let D := Finset.Icc 1 (n-1)
  have width := steps_in_ground lo
  have hF := actual_AP_partition (k:=k) (by omega : 1≤n) law D (Finset.Subset.refl D)
    (fun d _ S hs => long (subset F d hs) (card_two hs))
  rw [offTail,show Finset.Icc 1 (n-1)\D=∅ from Finset.sdiff_self _,
    Finset.sum_empty,Nat.add_zero] at hF
  let G := fun d => (StepAP F d).card
  have each (d) (hd : d∈D\steps) :
      h*G d+saved F n k h d=h*tail ((n-1)/d) k := by
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hd
    have ne : d≠1 := fun e => no (e ▸ (List.mem_toFinset.mpr (by decide) : 1∈steps))
    have cap := ProgressionTail20258.actual_step_tail (by omega : 1≤n)
      (Finset.mem_Icc.mp mem).1 law (fun S hs => long (subset F d hs) (card_two hs))
    rw [saved,rate,ite_eq_right ne,ite_eq_right no,←Nat.mul_add,Nat.add_sub_of_le cap]
  have all := Finset.sum_congr (rfl : D\steps=D\steps) each
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at all
  have split := Finset.sum_sdiff (f:=G) width
  rw [compact_tail_eq (by omega) width,offTail,Nat.mul_add,Nat.mul_add]
  change (F.filter IsAP).card≤1+∑ d∈D,G d at hF
  rw [←split] at hF
  have bound := Nat.mul_le_mul_left h hF
  simp only [Nat.mul_add] at bound
  simp only [G,D] at all bound
  omega

/-- A strengthened shadow estimate with the unused length allowance
on every nonunit stride on the left. -/
theorem shadow {x : ℕ} (small : 1≤x) (xn : x≤n) (actual : Legal (Ground x) F)
    (lo : 62≤n) (law : Legal (Ground n) F) (hp : p+(n+1)/2≤h)
    (long : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → k<S.card) :
    6000000*(h*F.card+(∑ S∈F,(Pool S).card)+(∑ d∈Finset.Icc 1 (n-1),saved F n k h d))+
      6000000*n.choose 3 ≤ grid n k h p+6000000*(h*(CrookedMembers F).card+p*(StepAP F 1).card)+
        6000000*x.choose 3 := by
  have cap := retained small xn actual lo law hp long
  have total := Nat.mul_le_mul_left 6000000 (outside lo law long h)
  have split : (F.filter IsAP).card+(CrookedMembers F).card=F.card := Finset.card_filter_add_card_filter_not _
  rw [←split,←Finset.sum_sdiff (f:=saved F n k h) (steps_in_ground lo),grid]
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.mul_one] at total cap ⊢
  omega

end JSP233.GradeBlank

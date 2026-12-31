module

public import Erdos272.Graded.N400.GradeCascade
public import Erdos272.Graded.N400.GradeMapped

@[expose] public section
namespace JSP233.GradeBracket
open StarCompletion APGeometry APCount41 APClasses88404 SourceBridge208 FarCapacity112
open FirstSparseCut20258 GradeTwice
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {n m a : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

private theorem total {U : Finset ℤ} {k : ℕ} {s : ℤ → ℕ}
    (pos : ∀ x∈U,1≤s x) (bound : ∀ x∈U,s x≤k) :
    (∑ d∈Finset.Icc 1 k,(U.filter fun x => d<s x).card)+U.card=∑ x∈U,s x := by
  have point (x) (hx : x∈U) :
      (∑ d∈Finset.Icc 1 k,if d<s x then 1 else 0)+1=s x := by
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,show ((Finset.Icc 1 k).filter fun d => d<s x)=Finset.Ico 1 (s x) by
      ext; simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ico]; have := bound _ hx;omega]
    rw [Nat.card_Ico]
    have := pos x hx
    omega
  have sum := Finset.sum_congr (rfl : U=U) point
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_comm] at sum
  simpa only [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one] using sum

/-- An outside point first used at stride s makes all s−1 earlier
slots unavailable, exactly the loss needed to sum the row bounds. -/
theorem least (law : Legal (Ground n) F) (cut : Cut n F m c T) (inF : A⊆F)
    (big : 7≤a) (large : ∀ S∈A,a+1≤MaxAPSize S) (few : ∀ S∈A,Defect S≤1)
    (dense : n*n<12*(StepAP F 1).card) :
    ∃ r t : ℕ,r≤n ∧
      (∑ S∈A,Defect S)+t≤r*GradeTwice.count n a+fixed n a m ∧
      4*(StepAP F 1).card≤(n-r+1)^2+4*(n+1+t+r) := by
  obtain ⟨C,P,lines,pay⟩ := collect law cut inF (by omega) large few
  let D := Finset.Icc 1 ((n-1)/a)
  let X := fun d => used n (C d) P
  let U := D.biUnion X
  have inside : U⊆Ground n := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..
  let H := fun x => D.filter (fun d => x∈X d)
  have ne (x) (hx : x∈U) : (H x).Nonempty := by
    obtain ⟨d,h,b⟩ := Finset.mem_biUnion.mp hx
    exact ⟨d,Finset.mem_filter.mpr ⟨h,b⟩⟩
  let s := fun x => if h : x∈U then (H x).min' (ne x h) else 0
  have mem (x) (hx : x∈U) : s x∈D ∧ x∈X (s x) := by
    refine Finset.mem_filter.mp (show s x∈H x from ?_)
    simpa only [s,dite_eq_left hx] using (H x).min'_mem (ne x hx)
  have inc (d) (hd : d∈D) : X d⊆U := Finset.subset_biUnion_of_mem X hd
  have le (d) (hd : d∈D) (x) (hx : x∈X d) : s x≤d := by
    simp only [s,dite_eq_left (inc d hd hx)]
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hd,hx⟩)
  let I := fun d => U.filter (fun x => d<s x)
  have tally := total (U:=U) (s:=s) (k:=(n-1)/a)
    (fun x h => (Finset.mem_Icc.mp (mem x h).1).1)
    (fun x h => (Finset.mem_Icc.mp (mem x h).1).2)
  change (∑ d∈D,(I d).card)+U.card=∑ x∈U,s x at tally
  have paid := pay U I inc (fun _ _ => Finset.filter_subset ..) (by
    intro d hd
    exact Finset.disjoint_left.mpr (fun x hx h => (le d hd x hx).not_gt (Finset.mem_filter.mp h).2)) (by
    intro d hd
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨gx,S,u,_⟩ := Finset.mem_filter.mp hx
    have := Finset.mem_Icc.mp hd
    have := le d (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) x (Finset.mem_filter.mpr ⟨gx,⟨S,u⟩⟩)
    have : 2*d<s x := (Finset.mem_filter.mp h).2
    omega)
  have w (x) (hx : x∈U) : Witness n (s x) (StepAP F 1) Low High x := by
    obtain ⟨d,hit⟩ := mem x hx
    obtain ⟨_,S,t⟩ := Finset.mem_filter.mp hit
    obtain ⟨i,u⟩ := Finset.mem_filter.mp t
    have h := lines _ d
    obtain ⟨_,ap⟩ := h.step S i
    exact witness law (h.sub i) (h.core S i) ap le_rfl ((show 8≤a+1 by omega).trans (h.large S i)) (h.few S i) u
  have ht := Finset.card_pos.mp (show 0<(StepAP F 1).card by omega)
  obtain ⟨b,_,hb⟩ := common_root law ht
  have area := cascade law dense s inside hb w
  have small := (Finset.card_le_card inside).trans_eq (ground_card n)
  exact ⟨U.card,∑ d∈D,(I d).card,small,paid,by omega⟩

end JSP233.GradeBracket

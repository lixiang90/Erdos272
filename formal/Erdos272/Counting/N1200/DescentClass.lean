module

public import Erdos272.Counting.N1200.DescentPivot

@[expose] public section
namespace JSP233.DescentCoset
open DoubleWindow (single Pivot)
open StrideWindow
open StarCompletion APGeometry SourceBridge208 FarCapacity112 ConcentratedPopulation20258
open scoped Classical BigOperators
set_option autoImplicit false

def extra (n a k top d : ℕ) :=
  if d≤second n a k then 0 else k*(reward a k top*min top ((n-1)/d+1+k))+k*k*(n/(a+1)-d)

theorem stride {n a k top d : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
    (legal : Legal (Ground n) A) (pos : 0<d) (fits : d*a<n) (apos : 0<a) (core : ∀ S∈A,MaximumAPCore S (P S))
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (large : ∀ S∈A,a+1≤(P S).card)
    (few : ∀ S∈A,(S\P S).card≤k) (size : ∀ S∈A,S.card≤top) :
    let bill := (∑ S∈A,(S\P S).card)+(if d≤second n a k then rebate n a k else 0)+extra n a k top d
    bill≤perStride n a k top d ∧ ∃ t : ℤ, ∃ H : Finset (Finset ℤ), Pivot A H P d t ∧
      bill+n*occupancy n a k d ≤ perStride n a k top d+(∑ S∈H,(S\P S).card) := by
  dsimp only
  classical
  by_cases early : d≤second n a k
  · simp only [extra,ite_eq_left early,Nat.add_zero]
    simpa only [ite_eq_left early] using DoubleWindow.stride legal pos fits apos core step large few size
  by_cases zero : k=0
  · subst k
    simpa only [extra,ite_eq_right early,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] using
      DoubleWindow.stride legal pos fits apos core step large few size
  let r := 2*a-min k (a/2)
  have rp : 0<r := by unfold r; have := min_le_right k (a/2); omega
  have nn : n≤d*r := by
    have : ¬ d*r≤n-1 := fun h => early ((Nat.le_div_iff_mul_le rp).mpr h)
    omega
  have occ : occupancy n a k d=1 := by
    change (if d*a<n then 1 else 0)+(if d*r<n then 1 else 0)=1
    rw [ite_eq_left fits,ite_eq_right (not_lt.mpr nn),Nat.add_zero]
  have wide : (n-1)/d+1≤r := by
    have e : ¬r≤(n-1)/d := by
      rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
      omega
    omega
  have short : (n-1)/d+1≤2*a := wide.trans (Nat.sub_le ..)
  let H (t : ℤ) := A.filter (fun S => t∈P S)
  have sub (t : ℤ) : H t⊆A := Finset.filter_subset _ _
  have pair (t x : ℤ) : ((H t).filter (fun S => x∈S\P S)).card≤occupancy n a k d := by
    have hit (S : Finset ℤ) (hs : S∈H t) : t∈P S := (Finset.mem_filter.mp hs).2
    have legalH : Legal (Ground n) (H t) := ⟨fun S hs => legal.1 S (sub t hs),
      fun S hs T ht => legal.2 S (sub t hs) T (sub t ht)⟩
    have bound := ResidualOccupancy208.actual_cumulative_occupancy (b:=k+1) legalH (by decide : 2≤2) P
      (fun S hs => maximum_core_is_maximal (core S (sub t hs))) (fun S hs => by
        obtain ⟨p,ap⟩ := step S (sub t hs)
        exact apAt_rebase ap (hit S hs)) hit (fun S hs => large S (sub t hs))
      (fun S hs R ap inc => (core S (sub t hs)).2.2 R inc ap) (fun _ => StepClass208.ratio_two) x
    apply (Finset.card_le_card ?_).trans (bound.trans_eq ?_)
    · intro S hs
      obtain ⟨mem,mark⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨mem,mark,Nat.lt_succ_of_le (few S (sub t mem))⟩
    · simp only [occupancy,ResidualSpan208.Span,Nat.add_sub_cancel,Nat.reduceSub,Nat.div_one,←Nat.cast_mul (α:=ℤ)]
      split_ifs <;> omega
  have outer (x : ℤ) : (A.filter (fun S => x∈S\P S)).card≤n*occupancy n a k d/(a+1) := by
    let G := A.filter (fun S => x∈S\P S)
    have ga : G⊆A := Finset.filter_subset _ _
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos a)).mpr
    calc
      _ = ∑ _S∈G,(a+1) := by simp [G]
      _ ≤ ∑ S∈G,(P S).card := Finset.sum_le_sum (fun S hs => large S (ga hs))
      _ ≤ occupancy n a k d*(Ground n).card := ResidualPool208.incidence_capacity G (Ground n) P _
        (fun S hs => (core S (ga hs)).1.trans (legal.1 S (ga hs))) (fun t _ => by
          have eq : G.filter (fun S => t∈P S)=(H t).filter (fun S => x∈S\P S) := by
            ext S; simp [G,H,and_comm,and_left_comm]
          rw [eq]; exact pair t x)
      _ = _ := by rw [ground_card,Nat.mul_comm]
  let s := min top ((n-1)/d+1+k)
  have meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty := by
    intro S hs T ht
    by_cases eq : S=T
    · subst T; simpa using (isAP_nonempty (core S hs).2.1).mono (core S hs).1
    · exact isAP_nonempty (legal.2 S hs T ht eq)
  have height (S) (hs : S∈A) : S.card≤s := by
    apply le_min (size S hs)
    have h := single (legal.1 S hs) (core S hs) (step S hs)
      (show (P S).card-1+1≤(P S).card by have := large S hs; omega)
    have limit := (Nat.le_div_iff_mul_le pos).mpr
      (show ((P S).card-1)*d≤n-1 by rw [Nat.mul_comm]; omega)
    have parts := Finset.card_sdiff_add_card_eq_card (core S hs).1
    have := few S hs
    omega
  rw [occ] at pair outer
  rw [Nat.mul_one] at outer
  let u := min (n/(a+1)) d
  have cap (x) : (A.filter (fun S => x∈S\P S)).card≤u :=
    le_min (outer x) (residues pos short
      (fun S hs => (core S hs).1.trans (legal.1 S hs)) step large pair x)
  obtain ⟨t,depth⟩ := pivot wide (top:=top) (s:=s) rfl (by omega : 0<k)
    (fun S hs => (core S hs).1.trans (legal.1 S hs)) step large meet height
    (fun S hs => Finset.card_le_card (core S hs).1) few pair cap
  let R := A.filter (fun S => t∉P S)
  have inc : R⊆A := Finset.filter_subset _ _
  have paid : ∑ S∈R,(S\P S).card≤k*R.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=R) (fun S hs => few S (inc hs))
  have rest : k*(A.filter fun S => t∉P S).card+k*(reward a k top*s)+k*k*(n/(a+1)-d)
      ≤k*(2*(k+1)*(2*s)+k*(n/(a+1))) := by
    have eq := congrArg (fun v => k*k*v) (show u+(n/(a+1)-d)=n/(a+1) by unfold u; omega)
    linarith only [eq,Nat.mul_le_mul_left k depth]
  have limit : (∑ S∈H t,(S\P S).card)≤n := by
    simpa only [ground_card,one_mul] using ResidualPool208.incidence_capacity
      (H t) (Ground n) (fun S => S\P S) 1 (fun S hs => Finset.sdiff_subset.trans (legal.1 S (sub t hs)))
      (fun x _ => pair t x)
  have prop : Pivot A (H t) P d t := by
    have hit : ∀ S∈H t,t∈P S := fun S hs => (Finset.mem_filter.mp hs).2
    refine ⟨sub t,?_,hit,fun x => (pair t x).trans ?_⟩
    · intro S hs
      obtain ⟨p,ap⟩ := step S (sub t hs)
      exact apAt_rebase ap (hit S hs)
    · decide
  have sum : (∑ S∈H t,(S\P S).card)+(∑ S∈R,(S\P S).card)=∑ S∈A,(S\P S).card :=
    Finset.sum_filter_add_sum_filter_not A (fun S => t∈P S) (fun S => (S\P S).card)
  simp only [perStride,extra,ite_eq_right early,occ,Nat.mul_one,Nat.add_zero]
  dsimp only [R] at paid sum
  dsimp only [s] at rest
  refine ⟨by omega,t,H t,prop,?_⟩
  omega

#print axioms stride
end JSP233.DescentCoset

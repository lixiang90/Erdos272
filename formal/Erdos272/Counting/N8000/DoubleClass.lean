module

public import Erdos272.Counting.N8000.DoublePivot

@[expose] public section
namespace JSP233.DoubleWindow
open StrideWindow
open StarCompletion APGeometry SourceBridge208 FarCapacity112 ConcentratedPopulation20258
open scoped Classical BigOperators
set_option autoImplicit false

theorem single {S P : Finset ℤ} {n a d : ℕ} (ground : S⊆Ground n)
    (core : MaximumAPCore S P) (stride : ∃ p,APAt (d:ℤ) p P) (len : a+1≤P.card) : d*a<n := by
  obtain ⟨p,ap⟩ := stride
  obtain ⟨t,ht⟩ := isAP_nonempty core.2.1
  have h := ResidualOccupancy208.actual_single_span ground core.1 (apAt_rebase ap ht) ht len
  rw [← Nat.cast_mul] at h
  omega

theorem stride {n a k top d : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
    (legal : Legal (Ground n) A) (pos : 0<d) (fits : d*a<n) (apos : 0<a) (core : ∀ S∈A,MaximumAPCore S (P S))
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (large : ∀ S∈A,a+1≤(P S).card)
    (few : ∀ S∈A,(S\P S).card≤k) (size : ∀ S∈A,S.card≤top) :
    let bill := (∑ S∈A,(S\P S).card)+(if d≤second n a k then rebate n a k else 0)
    bill≤perStride n a k top d ∧ ∃ t : ℤ, ∃ H : Finset (Finset ℤ), Pivot A H P d t ∧
      bill+n*occupancy n a k d ≤ perStride n a k top d+(∑ S∈H,(S\P S).card) := by
  dsimp only
  classical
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
  let o := occupancy n a k d
  let u := n*o/(a+1)
  let w := if k<a then min u (n/(a-k)) else u
  have charge (x : ℤ) : (A.filter (fun S => x∈S\P S)).card≤w := by
    unfold w
    split
    · next room => exact le_min (outer x) (shared_mark legal room core step large few x)
    · exact outer x
  have price : k*(k*u)+(n*o) ≥ k*(k*w)+n*o+(if d≤second n a k then rebate n a k else 0) := by
    have wu : w≤u := by unfold w; split; exact min_le_left ..; exact le_rfl
    by_cases early : d≤second n a k
    · rw [ite_eq_left early]
      by_cases room : k<a
      · have valid : 0<2*a-min k (a/2) := by have := min_le_right k (a/2); omega
        have gate := (Nat.le_div_iff_mul_le valid).mp early
        have occ : o=2 := by
          simp only [o,occupancy,ite_eq_left fits,ite_eq_left (show d*(2*a-min k (a/2))<n by omega)]
        have convert : u=2*n/(a+1) := by rw [show u=n*o/(a+1) from rfl,occ,Nat.mul_comm n 2]
        have eq : u=w+(2*n/(a+1)-n/(a-k)) := by
          simp only [w,ite_eq_left room,convert]; omega
        have pay := congrArg (fun b => k*(k*b)) eq
        simp only [Nat.mul_add,←Nat.mul_assoc] at pay
        simp only [rebate,ite_eq_left room,←Nat.mul_assoc]
        omega
      · simp only [rebate,ite_eq_right room,Nat.add_zero]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.mul_le_mul_left k wu)) _
    · rw [ite_eq_right early,Nat.add_zero]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.mul_le_mul_left k wu)) _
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
  obtain ⟨t,depth⟩ := ConcentratedCores20258.pivot step meet height pair
  let R := A.filter (fun S => t∉P S)
  have inc : R⊆A := Finset.filter_subset _ _
  have tail := ConcentratedMarks20258.sparse (A:=R)
    (fun S hs => isAP_nonempty (core S (inc hs)).2.1) (fun S hs => step S (inc hs))
    (fun S hs T ht => meet S (inc hs) T (inc ht)) (fun S hs => few S (inc hs)) depth
    (fun x => (Finset.card_le_card (Finset.filter_subset_filter _ inc)).trans (charge x))
  have paid : ∑ S∈R,(S\P S).card≤k*R.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=R) (fun S hs => few S (inc hs))
  have rest : (∑ S∈R,(S\P S).card) ≤ k*(2*(k+1)*(2*s*o)+k*w) := paid.trans (Nat.mul_le_mul_left k tail)
  have pivot : (∑ S∈H t,(S\P S).card)≤n*o := by
    simpa only [ground_card,Nat.mul_comm n] using ResidualPool208.incidence_capacity
      (H t) (Ground n) (fun S => S\P S) _ (fun S hs => Finset.sdiff_subset.trans (legal.1 S (sub t hs)))
      (fun x _ => pair t x)
  have prop : Pivot A (H t) P d t := by
    have hit : ∀ S∈H t,t∈P S := fun S hs => (Finset.mem_filter.mp hs).2
    refine ⟨sub t,?_,hit,fun x => (pair t x).trans ?_⟩
    · intro S hs
      obtain ⟨p,ap⟩ := step S (sub t hs)
      exact apAt_rebase ap (hit S hs)
    · unfold occupancy; split_ifs <;> decide
  have sum : (∑ S∈H t,(S\P S).card)+(∑ S∈R,(S\P S).card)=∑ S∈A,(S\P S).card :=
    Finset.sum_filter_add_sum_filter_not A (fun S => t∈P S) (fun S => (S\P S).card)
  have eq : perStride n a k top d=n*o+k*(2*(k+1)*(2*s*o)+k*u) := rfl
  have save : (∑ S∈A,(S\P S).card)+(if d≤second n a k then rebate n a k else 0)+n*o ≤
      perStride n a k top d+(∑ S∈H t,(S\P S).card) := by
    rw [Nat.mul_add] at rest eq
    omega
  exact ⟨by omega,t,H t,prop,save⟩

#print axioms stride
end JSP233.DoubleWindow

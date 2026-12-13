module

public import Erdos272.Counting.N1700.FocalClass
public import Erdos272.Counting.N1160.TwinLine
public import Erdos272.Counting.N1160.TwinBlocks

@[expose] public section
namespace JSP233.TwinStride
open DoubleWindow (single Pivot)
open StrideWindow
open StarCompletion APGeometry SourceBridge208 FarCapacity112 ConcentratedPopulation20258
open scoped Classical BigOperators
set_option autoImplicit false

open FocalWindow (width refund refund_eq)
def old (n a k : ℕ) := if k<a then min (n*2/(a+1)) (n/(a-k)) else n*2/(a+1)
def limit (n a k d : ℕ) :=
  if k<a then min (old n a k) (d*(((n-1)/d-k)/(a-k))) else old n a k
def line (n a k d : ℕ) := k*k*(old n a k-limit n a k d)
def edge (n a k top d : ℕ) :=
  let h := (n-1)/d+1
  if k=1 ∧ old n a k≤2*top then 4*(min (2*top) h-min top h) else 0
def extra (n a k top d : ℕ) := FocalWindow.extra n a k top d +
  if d≤second n a k then line n a k d+edge n a k top d else 0

private theorem refinePivot {n a k top d : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
    (sub : ∀ S∈A,P S⊆Ground n) (nonempty : ∀ S∈A,(P S).Nonempty)
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty)
    {s : ℕ} (size : ∀ S∈A,S.card≤s) (len : ∀ S∈A,(P S).card≤s)
    (few : ∀ S∈A,(S\P S).card≤k)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤2)
    (outer : ∀ x,(A.filter (fun S => x∈S\P S)).card≤limit n a k d)
    (fit : s=min top ((n-1)/d+1+k)) :
    ∃ t,k*(A.filter (fun S => t∉P S)).card+line n a k d+edge n a k top d≤
      k*(2*(k*(width s ((n-1)/d+1)*2)+s*2)+k*old n a k) := by
  have available : limit n a k d≤old n a k := by unfold limit; split <;> omega
  have save : line n a k d + k*(k*limit n a k d)=k*(k*old n a k) := by
    unfold line
    rw [Nat.mul_assoc,←Nat.mul_add,←Nat.mul_add,Nat.sub_add_cancel available]
  by_cases pay : 0<edge n a k top d
  · unfold edge at pay
    dsimp only at pay
    split at pay
    swap
    · omega
    next h =>
      obtain ⟨rfl,ok⟩ := h
      have cheap : limit n a 1 d≤s*2 := by omega
      obtain ⟨t,tight⟩ := TwinBlocks.pivot sub nonempty step meet size len few pair outer cheap
      refine ⟨t,?_⟩
      unfold edge width
      dsimp only
      split <;> omega
  obtain ⟨t,bound⟩ := FocalWindow.pivot sub nonempty step meet size len few pair outer
  refine ⟨t,?_⟩
  have zero := Nat.eq_zero_of_not_pos pay
  linarith only [Nat.mul_le_mul_left k bound,save,zero]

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
  swap
  · simpa only [extra,ite_eq_right early,Nat.add_zero] using
      FocalWindow.stride legal pos fits apos core step large few size
  have valid : 0<2*a-min k (a/2) := by have := min_le_right k (a/2); omega
  have gate := (Nat.le_div_iff_mul_le valid).mp early
  have occ : occupancy n a k d=2 := by
    simp only [occupancy,ite_eq_left fits,ite_eq_left (show d*(2*a-min k (a/2))<n by omega)]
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
  let u := n*2/(a+1)
  let w := if k<a then min u (n/(a-k)) else u
  have charge (x : ℤ) : (A.filter (fun S => x∈S\P S)).card≤w := by
    unfold w
    split
    · next room => exact le_min (outer x) (shared_mark legal room core step large few x)
    · exact outer x
  have price : k*(k*w)+rebate n a k=k*(k*u) := by
    by_cases room : k<a
    · have eq : u=w+(2*n/(a+1)-n/(a-k)) := by
        simp only [w,ite_eq_left room,u,Nat.mul_comm n 2]; omega
      conv => rhs; rw [eq]
      simp only [rebate,ite_eq_left room,Nat.mul_add,←Nat.mul_assoc]
    · simp only [rebate,w,ite_eq_right room,Nat.add_zero]
  have better (x : ℤ) : (A.filter (fun S => x∈S\P S)).card≤limit n a k d := by
    unfold limit
    split
    · next room => exact le_min (charge x) (TwinLine.shared_mark legal room pos core step large few x)
    · exact charge x
  obtain ⟨t,depth⟩ := refinePivot (top:=top) (fun S hs => (core S hs).1.trans (legal.1 S hs))
    (fun S hs => isAP_nonempty (core S hs).2.1) step meet height
    (fun S hs => (Finset.card_le_card (core S hs).1).trans (height S hs)) few pair better rfl
  let R := A.filter (fun S => t∉P S)
  have inc : R⊆A := Finset.filter_subset _ _
  have paid : ∑ S∈R,(S\P S).card≤k*R.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=R) (fun S hs => few S (inc hs))
  have rest : (∑ S∈R,(S\P S).card)+rebate n a k+refund s k ((n-1)/d+1)+
      (line n a k d+edge n a k top d)≤
      k*(2*(k+1)*(2*s*2)+k*u) := by
    change k*(k*old n a k)+rebate n a k=k*(k*u) at price
    dsimp only [R] at paid
    nlinarith only [paid,depth,price,refund_eq s k ((n-1)/d+1)]
  have limit : (∑ S∈H t,(S\P S).card)≤n*2 := by
    simpa only [ground_card,Nat.mul_comm n 2] using ResidualPool208.incidence_capacity
      (H t) (Ground n) (fun S => S\P S) 2 (fun S hs => Finset.sdiff_subset.trans (legal.1 S (sub t hs)))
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
  simp only [perStride,extra,FocalWindow.extra,CosetWindow.extra,ite_eq_left early,occ,Nat.zero_add]
  dsimp only [R,s,u] at rest
  dsimp only [R] at sum
  refine ⟨by omega,t,H t,prop,?_⟩
  omega

#print axioms stride
end JSP233.TwinStride

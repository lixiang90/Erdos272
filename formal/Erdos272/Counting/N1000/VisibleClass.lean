module

public import Erdos272.Counting.N1000.VisiblePivot

@[expose] public section
namespace JSP233.VisibleWindow
open DoubleWindow (Pivot single)
open StrideWindow SplitWindow CoverWindow
open StarCompletion APGeometry SourceBridge208 FarCapacity112 ConcentratedPopulation20258
open scoped Classical BigOperators
set_option autoImplicit false

def depth (n a k d : ℕ) :=
  if d≤second n a k then TwinStride.limit n a k d else min (n/(a+1)) d

def scale (n a k d : ℕ) := 2*k*(k+1)*occupancy n a k d

def fixedPart (n a k d : ℕ) := scale n a k d*(k+2)+k*k*depth n a k d

theorem exterior {n a k d : ℕ} {F A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
    (law : Legal (Ground n) F) (inF : A⊆F)
    (pos : 0<d) (fits : d*a<n) (apos : 0<a) (core : ∀ S∈A,MaximumAPCore S (P S))
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (large : ∀ S∈A,a+1≤(P S).card)
    (few : ∀ S∈A,(S\P S).card≤k) :
    (∑ S∈A,(S\P S).card)+(∑ x∈Ground n,loss n a k d (zone F x).card)≤
      n*occupancy n a k d+fixedPart n a k d+scale n a k d*((n-(barrier F n a k d).card)/d) := by
  classical
  have legal : Legal (Ground n) A := ⟨fun S hs => law.1 S (inF hs),
    fun S hs T ht => law.2 S (inF hs) T (inF ht)⟩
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
  have meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty := by
    intro S hs T ht
    by_cases eq : S=T
    · subst T; simpa using (isAP_nonempty (core S hs).2.1).mono (core S hs).1
    · exact isAP_nonempty (legal.2 S hs T ht eq)
  have charge (x : ℤ) : (A.filter (fun S => x∈S\P S)).card≤depth n a k d := by
    unfold depth
    split
    · next early =>
      have valid : 0<2*a-min k (a/2) := by have := min_le_right k (a/2); omega
      have gate := (Nat.le_div_iff_mul_le valid).mp early
      have occ : occupancy n a k d=2 := by
        simp only [occupancy,ite_eq_left fits,ite_eq_left (show d*(2*a-min k (a/2))<n by omega)]
      rw [occ] at outer
      unfold TwinStride.limit TwinStride.old
      split
      · next room =>
        exact le_min (le_min (outer x) (shared_mark legal room core step large few x))
          (TwinLine.shared_mark legal room pos core step large few x)
      · exact outer x
    next early =>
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
      rw [occ] at pair outer
      rw [Nat.mul_one] at outer
      exact le_min (outer x) (DescentCoset.residues pos short
        (fun S hs => (core S hs).1.trans (legal.1 S hs)) step large pair x)
  let I := barrier F n a k d
  let s := (n-I.card)/d+2+k
  have point (S) (hs : S∈A) : ∃ t∈P S,APAt (d:ℤ) t (P S) := by
    obtain ⟨t,h⟩ := isAP_nonempty (core S hs).2.1
    obtain ⟨p,ap⟩ := step S hs
    exact ⟨t,h,apAt_rebase ap h⟩
  have size (S) (hs : S∈A) : (S\I).card≤s := by
    obtain ⟨t,h,ap⟩ := point S hs
    have inc : S\I⊆(P S\I)∪(S\P S) := by
      intro x hx
      simp only [Finset.mem_sdiff,Finset.mem_union] at *
      tauto
    exact (Finset.card_le_card inc).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (visible law pos ((core S hs).1.trans (legal.1 S hs)) ap h a k) (few S hs)))
  obtain ⟨t,cap⟩ := pivot (fun S hs => (core S hs).1.trans (legal.1 S hs))
    (fun S hs => isAP_nonempty (core S hs).2.1) step meet size
    (fun _ _ sub ap h => (visible law pos sub ap h a k).trans (Nat.le_add_right ..))
    (by
      intro S hs x m
      obtain ⟨p,h,ap⟩ := point S hs
      exact absent law (inF hs) pos (core S hs) ap h (large S hs) (few S hs) m) few pair charge
  have hit : ∀ S∈H t,t∈P S := fun S hs => (Finset.mem_filter.mp hs).2
  have prop : Pivot F (H t) P d t := by
    refine ⟨(sub t).trans inF,?_,hit,fun x => (pair t x).trans ?_⟩
    · intro S hs
      obtain ⟨p,ap⟩ := step S (sub t hs)
      exact apAt_rebase ap (hit S hs)
    · unfold occupancy; split_ifs <;> omega
  have cost := pivot_bound law pos fits apos (fun S hs => core S (sub t hs))
    (fun S hs => large S (sub t hs)) (fun S hs => few S (sub t hs)) prop
  let R := A.filter (fun S => t∉P S)
  have inc : R⊆A := Finset.filter_subset _ _
  have paid : ∑ S∈R,(S\P S).card≤k*R.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=R) (fun S hs => few S (inc hs))
  have sum : (∑ S∈H t,(S\P S).card)+(∑ S∈R,(S\P S).card)=∑ S∈A,(S\P S).card :=
    Finset.sum_filter_add_sum_filter_not A (fun S => t∈P S) (fun S => (S\P S).card)
  have tail : k*R.card≤fixedPart n a k d+scale n a k d*((n-I.card)/d) := by
    apply (Nat.mul_le_mul_left k cap).trans
    unfold fixedPart scale s
    exact le_of_eq (by ring)
  unfold I at tail
  omega

#print axioms exterior
end JSP233.VisibleWindow

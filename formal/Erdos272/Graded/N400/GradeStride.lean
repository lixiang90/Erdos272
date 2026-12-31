module

public import Erdos272.Graded.N400.GradeDepth
public import Erdos272.Counting.N1000.VisibleMarks

@[expose] public section
namespace JSP233.GradeContact
open DoubleWindow (Pivot single)
open StrideWindow CoverWindow SpanWindow
open VisibleWindow (depth scale)
open StarCompletion APGeometry SourceBridge208 FarCapacity112 ConcentratedPopulation20258
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {n d a b k : ℕ} {A F : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}

/-- Retain both the common-site occupancy and the whole-line capacity
from the two stride ranges in SpanWindow.exterior. -/
theorem occupy (legal : Legal (Ground n) A) (pos : 0<d) (fits : d*a<n) (apos : 0<a)
    (core : ∀ S∈A,MaximumAPCore S (P S)) (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S))
    (large : ∀ S∈A,a+1≤(P S).card) (few : ∀ S∈A,(S\P S).card≤k) :
    (∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤occupancy n a k d) ∧
      ∀ x,(A.filter (fun S => x∈S\P S)).card≤depth n a k d := by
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
  exact ⟨pair,charge⟩

def residual (n a b k d B D : ℕ) :=
  let o := occupancy n a k d
  k*limit k (B*o) (D*o) (reach n d a b k o) (depth n a k d)

def full (n a b k d : ℕ) :=
  let w := (n-1)/d+1
  let s := min b w+k
  residual n a b k d s (max s (min (breadth (occupancy n a k d) a k b) w))

def exterior (n a b k d : ℕ) := residual n a b k d (k+2) (k+2)

/-- A single residual argument with two choices of forbidden interval.
Both estimates preserve the discount already earned at the pivot. -/
theorem stride (law : Legal (Ground n) F) (inF : A⊆F)
    (pos : 0<d) (fits : d*a<n) (apos : 0<a) (core : ∀ S∈A,MaximumAPCore S (P S))
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (large : ∀ S∈A,a+1≤(P S).card)
    (top : ∀ S∈A,(P S).card≤b) (few : ∀ S∈A,(S\P S).card≤k) :
    let total := (∑ S∈A,(S\P S).card)+(∑ x∈Ground n,loss n a k d (zone F x).card)
    total≤n*occupancy n a k d+full n a b k d ∧
      total≤n*occupancy n a k d+exterior n a b k d+
        scale n a k d*((n-(barrier F n a k d).card)/d) := by
  dsimp only
  have legal : Legal (Ground n) A := ⟨fun S hs => law.1 S (inF hs),
    fun S hs T ht => law.2 S (inF hs) T (inF ht)⟩
  let H (t : ℤ) := A.filter (fun S => t∈P S)
  have sub (t : ℤ) : H t⊆A := Finset.filter_subset _ _
  obtain ⟨pair,charge⟩ := occupy legal pos fits apos core step large few
  have meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty := by
    intro S hs T ht
    by_cases eq : S=T
    · subst T; simpa using (isAP_nonempty (core S hs).2.1).mono (core S hs).1
    · exact isAP_nonempty (legal.2 S hs T ht eq)
  let o := occupancy n a k d
  have bound (J : Finset ℤ) (B D v : ℕ) (wide : B≤D)
      (short : ∀ S∈A,(P S\J).card+k≤B+v)
      (width : ∀ U z, U⊆Ground n → APAt (d:ℤ) z U → z∈U → U.card≤min (breadth (occupancy n a k d) a k b) ((n-1)/d+1) →
        (U\J).card≤D+v)
      (avoid : ∀ S∈A,∀ x∈S\P S,x∉J) :
      (∑ S∈A,(S\P S).card)+(∑ x∈Ground n,loss n a k d (zone F x).card)≤
        n*o+residual n a b k d B D+scale n a k d*v := by
    have size (S) (hs : S∈A) : (S\J).card≤B+v := by
      have inc : S\J⊆(P S\J)∪(S\P S) := by
        intro x hx
        simp only [Finset.mem_sdiff,Finset.mem_union] at *
        tauto
      exact (Finset.card_le_card inc).trans ((Finset.card_union_le ..).trans
        ((Nat.add_le_add_left (few S hs) _).trans (short S hs)))
    obtain ⟨t,cap⟩ := pivot legal core (fun S hs => (core S hs).1.trans (legal.1 S hs))
      (fun S hs => isAP_nonempty (core S hs).2.1) step meet size large top
      (Nat.add_le_add_right wide v) (Nat.add_mul B v o) (Nat.add_mul D v o)
      width avoid few pair charge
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
    have tail : k*R.card≤residual n a b k d B D+scale n a k d*v := by
      apply (Nat.mul_le_mul_left k cap).trans
      unfold residual scale
      dsimp only [o]
      exact le_of_eq (by ring)
    unfold o
    omega
  constructor
  · let w := (n-1)/d+1
    let s := min b w+k
    have cap := bound ∅ s (max s (min (breadth (occupancy n a k d) a k b) w)) 0 (le_max_left ..) (by
      intro S hs
      have singleP := single (legal.1 S hs) (core S hs) (step S hs)
        (show (P S).card-1+1≤(P S).card by have := large S hs; omega)
      have len := (Nat.le_div_iff_mul_le pos).mpr
        (show ((P S).card-1)*d≤n-1 by rw [Nat.mul_comm]; omega)
      have := top S hs
      rw [Finset.sdiff_empty]
      unfold s w
      omega) (by
      intro U z _ _ _ h
      rw [Finset.sdiff_empty]
      exact (h.trans (le_max_right ..)).trans (Nat.le_add_right ..)) (by simp)
    rw [Nat.mul_zero,Nat.add_zero] at cap
    exact cap
  let I := barrier F n a k d
  apply bound I (k+2) (k+2) ((n-I.card)/d) le_rfl
  · intro S hs
    obtain ⟨t,h⟩ := isAP_nonempty (core S hs).2.1
    obtain ⟨p,ap⟩ := step S hs
    have r := visible law pos ((core S hs).1.trans (legal.1 S hs)) (apAt_rebase ap h) h a k
    unfold I
    omega
  · intro U z sub ap h _
    have := visible law pos sub ap h a k
    unfold I
    omega
  · intro S hs x mark
    obtain ⟨t,h⟩ := isAP_nonempty (core S hs).2.1
    obtain ⟨p,ap⟩ := step S hs
    exact absent law (inF hs) pos fits (core S hs) (apAt_rebase ap h) h (large S hs) (few S hs) mark

end JSP233.GradeContact

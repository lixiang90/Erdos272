module

public import Erdos272.Graded.N365.GradeBelowWindow
public import Erdos272.Graded.N400.GradePair
import all Erdos272.Graded.N400.GradePair

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39 AnchorCompletion38
open IntrinsicTriples208 Density41
open CenterFill (fits grid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

/-- Short crooked sets which avoid both points, counted before any deletions. -/
noncomputable def away (F : Finset (Finset ℤ)) (x y : ℤ) (k : ℕ) :=
  (CrookedMembers F).filter fun S => x∉S ∧ y∉S ∧ S.card<k

variable {N m h k r a b t : ℕ} {F : Finset (Finset ℤ)} {x y : ℤ}

private def AtPoint (F : Finset (Finset ℤ)) (x : ℤ) (a m : ℕ) : Prop :=
  3≤a ∧ a≤m ∧ (RootPart (CrookedMembers F) x).card≤DegreeBudget N a ∧
    ∀ S∈CrookedMembers F, x∉S → a≤S.card

private theorem points (law : Legal (Ground N) F) (bad : B N<F.card)
    (miss : ∃ Q∈CrookedMembers F,x∉Q ∧ Q.card≤m) :
    ∃ a, AtPoint (N:=N) F x a m := by
  obtain ⟨Q,hq,out,sz⟩ := miss
  let A := (CrookedMembers F).filter fun S => x∉S
  have q : Q∈A := Finset.mem_filter.mpr ⟨hq,out⟩
  obtain ⟨V,hv,least⟩ := Finset.exists_min_image A Finset.card ⟨Q,q⟩
  obtain ⟨cr,v⟩ := Finset.mem_filter.mp hv
  obtain ⟨mem,no⟩ := Finset.mem_filter.mp cr
  refine ⟨V.card,?_,(least Q q).trans sz,MixedOmitter20258.actual_degree law mem v,
    fun S hs e => least S (Finset.mem_filter.mpr ⟨hs,e⟩)⟩
  have ne := SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) mem
  exact le_of_not_gt fun sm => no (nonempty_card_le_two_isAP ne (by omega))

/-- If a point is omitted, the triple cost is at least the price at its
first omission. Only members avoiding both points can have an unpaid balance. -/
private theorem both_cost (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (ne : x≠y) (u : AtPoint (N:=N) F x a m)
    (v : AtPoint (N:=N) F y b m) (span : m≤30) (size : 4≤k ∧ k≤35)
    (tall : h≤UniformNumeric84364.value k) :
    h*(CrookedMembers F).card ≤ GradeFresh.used (CrookedMembers F) +
      (h-GradeWeight.price b)*DegreeBudget N a+(h-GradeWeight.price a)*DegreeBudget N b+
      (GradeWeight.price b-1)*N+h*(away F x y k).card := by
  let A := CrookedMembers F
  let D := A.filter fun S => x∈S ∧ y∈S
  have both : D.card≤N := by
    rcases D.eq_empty_or_nonempty with nil|pos
    · simp [nil]
    have sub : D⊆A := Finset.filter_subset _ _
    have inc : D⊆F := sub.trans (Finset.filter_subset _ _)
    have leg : Legal (Ground N) D := ⟨fun S hs => law.1 S (inc hs),
      fun S hs T ht => law.2 S (inc hs) T (inc ht)⟩
    have cap := actual_two_point_crooked_ground_capacity _ D x y ne pos leg
      (fun S hs => (Finset.mem_filter.mp (sub hs)).2)
      (fun S hs => (Finset.mem_filter.mp hs).2.1) (fun S hs => (Finset.mem_filter.mp hs).2.2)
    rw [ground_card] at cap
    omega
  have each (S) (hs : S∈A) :
      h≤(Pool S).card+(if x∈S then h-GradeWeight.price b else 0)+(if y∈S then h-GradeWeight.price a else 0)+
        (if x∈S ∧ y∈S then GradeWeight.price b-1 else 0)+(if x∉S ∧ y∉S ∧ S.card<k then h else 0) := by
    obtain ⟨hf,out⟩ := Finset.mem_filter.mp hs
    have one := GradeAvoiders.one_triple (by omega : N≤2^18) (law.1 S hf) out
      (SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) hf)
    have pay {i : ℕ} (high : i≤35) (len : i≤S.card) : GradeWeight.price i≤(Pool S).card := by
      unfold GradeWeight.price
      split
      · exact UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S hf) out
          (by omega) (by omega) len le_rfl
      exact one
    by_cases p : x∈S
    · by_cases q : y∈S
      · simp only [p,q,ite_true,and_self]; omega
      have := pay (v.2.1.trans (by omega)) (v.2.2.2 S hs q)
      rw [ite_eq_left p]; omega
    by_cases q : y∈S
    · have := pay (u.2.1.trans (by omega)) (u.2.2.2 S hs p)
      rw [ite_eq_left q]; omega
    by_cases short : S.card<k
    · rw [ite_eq_left (show x∉S ∧ y∉S ∧ S.card<k from ⟨p,q,short⟩)]; omega
    have high := pay size.2 (le_of_not_gt short)
    rw [GradeWeight.price,ite_eq_left size.1] at high
    omega
  have sum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at sum
  have l := Nat.mul_le_mul_right (h-GradeWeight.price b) u.2.2.1
  have r := Nat.mul_le_mul_right (h-GradeWeight.price a) v.2.2.1
  have z := Nat.mul_le_mul_right (GradeWeight.price b-1) both
  unfold D A at z
  unfold RootPart at l r
  unfold A at sum
  unfold GradeFresh.used away
  linarith only [l,r,z,sum]

/-- The normalized degree budget increases with the ground size.
Use one finite comparison of the two omission lengths for the whole band. -/
private theorem scale399 (lo : 290≤N) (hi : N≤399) (sm : a≤30) :
    DegreeBudget N a*399 ≤ (a*(399-2)-a*(a-1)/2)*N := by
  have x := degreeBudget_closed N a (by omega) (by omega)
  have y := degreeBudget_closed 399 a (by omega) (by omega)
  have eq : a*(399-2)-a*(a-1)/2=DegreeBudget 399 a := by rw [Nat.choose_two_right] at y; omega
  rw [eq]
  have id {s : ℕ} (hs : 2≤s) (e : DegreeBudget s a+a.choose 2=a*(s-2)) :
      DegreeBudget s a+(a.choose 2+2*a)=a*s := by
    rw [←Nat.add_assoc,e,mul_comm 2,←Nat.mul_add,Nat.sub_add_cancel hs]
  have left := congrArg (· * 399) (id (by omega) x)
  have right := congrArg (· * N) (id (by omega) y)
  linarith only [left,right,Nat.mul_le_mul_left (a.choose 2+2*a) hi]

private theorem lower_pair (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (miss : ∀ z∈Ground N,∃ Q∈CrookedMembers F,z∉Q ∧ Q.card≤m)
    (span : m≤30) (size : 4≤k ∧ k≤35) (ht : (N+1)/2≤h) (tall : h≤UniformNumeric84364.value k)
    (table : GradePair.pairs 399 m h 1 r=true)
    (fit : fits N N 5 h 0 (r*N+h*(20*m+t))) (hx : x∈Ground N) (hy : y∈Ground N) (ne : x≠y) :
    t<(away F x y k).card := by
  obtain ⟨c,hc,short⟩ := GradeFresh.common (by omega) hi law bad
  obtain ⟨Q,hq,out,sm⟩ := miss c hc
  have bill := trim (d:=5) (p:=0) (by omega) law (by omega : 0+(N+1)/2≤h)
    (fun S hs len => short S hs (by unfold GradeFresh.initial; split_ifs <;> omega))
    (Finset.mem_filter.mp hq).1 out
  have ordered {x y : ℤ} {a b : ℕ} (diff : x≠y)
      (u : AtPoint (N:=N) F x a m) (v : AtPoint (N:=N) F y b m) (ba : b≤a) :
      t<(away F x y k).card := by
    have am := u.2.1
    have lb := v.1
    have val := List.all_eq_true.mp table a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    have paid := of_decide_eq_true (List.all_eq_true.mp val b (List.mem_range'_1.mpr ⟨lb,by omega⟩))
    have cap : (h-GradeWeight.price b)*DegreeBudget N a+(h-GradeWeight.price a)*DegreeBudget N b+
        (GradeWeight.price b-1)*N ≤ r*N := by
      apply le_of_mul_le_mul_right _ (by decide : 0<399)
      have s := Nat.mul_le_mul_left (h-GradeWeight.price b) (scale399 (a:=a) lo hi (by omega))
      have w := Nat.mul_le_mul_left (h-GradeWeight.price a) (scale399 (a:=b) lo hi (by omega))
      unfold GradePair.charge at paid
      dsimp only at paid
      linarith only [s,w,Nat.mul_le_mul_right N paid]
    by_contra! small
    have cost := both_cost lo hi law bad diff u v span size tall
    have e := Nat.mul_le_mul_left h small
    have f := Nat.mul_le_mul_left h (Nat.mul_le_mul_left 20 sm)
    rw [show (∑ i∈Finset.range (5+1),i.choose 2)=20 by decide,Nat.mul_comm Q.card] at bill
    unfold fits at fit
    rw [B,Nat.choose_two_right] at bad
    have force := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<h)
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.zero_mul] at bill fit force
    omega
  obtain ⟨a,u⟩ := points law bad (miss x hx)
  obtain ⟨b,v⟩ := points law bad (miss y hy)
  rcases le_total b a with ba|ab
  · exact ordered ne u v ba
  have flip : away F x y k=away F y x k := by
    ext S
    simp only [away,Finset.mem_filter]
    tauto
  rw [flip]
  exact ordered ne.symm v u ab

/-- A uniform limit on the first crooked omission of each point. -/
def Omits (N : ℕ) (F : Finset (Finset ℤ)) (m : ℕ) :=
  ∀ z∈Ground N,∃ Q∈CrookedMembers F,z∉Q ∧ Q.card≤m

theorem First.omits {c : ℤ} {T : Finset ℤ} (cut : First N F m c T) (le : m≤k) :
    Omits N F k := by
  intro x hx
  obtain ⟨Q,hq,out,sz⟩ := cut.all_miss x hx
  exact ⟨Q,hq,out,sz.trans le⟩

open GradeRange (chunk)

theorem avoid23 (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (miss : Omits N F 23) (hx : x∈Ground N) (hy : y∈Ground N) (ne : x≠y) :
    N/4<(away F x y 29).card := by
  have ok : (List.range' 290 110).all (fun n =>
      decide (fits n n 5 239 0 (5745*n+239*(20*23+n/4))))=true := by
    iterate 10 (apply chunk 10; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact lower_pair (h:=239) (r:=5745) (by omega) hi law bad miss (by decide) (by decide)
    (by omega) (by decide +kernel) (by as_aux_lemma => decide +kernel)
    (of_decide_eq_true (List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨lo,by omega⟩))) hx hy ne

theorem avoid25 (lo : 310≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (miss : Omits N F 25) (hx : x∈Ground N) (hy : y∈Ground N) (ne : x≠y) :
    N/2<(away F x y 31).card := by
  have ok : (List.range' 310 90).all (fun n =>
      decide (fits n n 5 250 0 (6342*n+250*(20*25+n/2))))=true := by
    iterate 8 (apply chunk 10; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact lower_pair (h:=250) (r:=6342) (by omega) hi law bad miss (by decide) (by decide)
    (by omega) (by decide +kernel) (by as_aux_lemma => decide +kernel)
    (of_decide_eq_true (List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨lo,by omega⟩))) hx hy ne

theorem avoid20 (lo : 365≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (miss : Omits N F 20) (hx : x∈Ground N) (hy : y∈Ground N) (ne : x≠y) :
    5*N<(away F x y 33).card := by
  have ok : (List.range' 365 35).all (fun n =>
      decide (fits n n 5 306 0 (7866*n+306*(20*20+5*n))))=true := by
    iterate 3 (apply chunk 10; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact lower_pair (h:=306) (r:=7866) (by omega) hi law bad miss (by decide) (by decide)
    (by omega) (by decide +kernel) (by as_aux_lemma => decide +kernel)
    (of_decide_eq_true (List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨lo,by omega⟩))) hx hy ne

/-- The two point obstruction also rules out pairs as shortest members
without using a lower bound on the ground size of 400. -/
theorem shortest {c : ℤ} {T : Finset ℤ} (lo : 290≤N) (hi : N≤399)
    (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : FirstSparseCut20258.Cut N F m c T) (top : m≤23) :
    ∃ P∈F,3≤P.card ∧ ∀ S∈F,P.card≤S.card := by
  classical
  obtain ⟨P,hp,two,_,least⟩ := GradeWeight.minimum law bad cut
  refine ⟨P,hp,?_,least⟩
  by_contra! small
  have miss : Omits N F 23 := by
    intro z hz
    obtain ⟨Q,hq,out,sz⟩ := cut.crooked z hz
    exact ⟨Q,hq,out,sz.trans top⟩
  obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp (show P.card=2 by omega)
  have hx : x∈({x,y} : Finset ℤ) := by simp
  have hy : y∈({x,y} : Finset ℤ) := by simp
  have many := avoid23 lo hi law bad miss (law.1 _ hp hx) (law.1 _ hp hy) ne
  obtain ⟨S,hs⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt many)
  obtain ⟨mem,out,other,_⟩ := Finset.mem_filter.mp hs
  obtain ⟨z,hz⟩ := isAP_nonempty (law.2 _ hp S (Finset.mem_filter.mp mem).1
    (by rintro rfl; exact out hx))
  obtain ⟨inP,inS⟩ := Finset.mem_inter.mp hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at inP
  rcases inP with rfl|rfl
  · exact out inS
  · exact other inS

end JSP233.GradeBelow

module

public import Erdos272.Graded.N400.GradeLong
public import Erdos272.Graded.N400.GradeIncidence
public import Erdos272.Graded.N400.GradeAvoiders

@[expose] public section
namespace JSP233.GradeRange
/-- Split the numeric check into small independently reduced subterms. -/
theorem chunk (k : ℕ) {f : ℕ → Bool} {a b : ℕ}
    (head : (List.range' a k).all f=true)
    (tail : (List.range' (a+k) b).all f=true) : (List.range' a (b+k)).all f=true := by
  rw [Nat.add_comm b k,←List.range'_append_1,List.all_append,head,tail]; rfl
end JSP233.GradeRange

namespace JSP233.GradeLayers
open StarCompletion PrivatePairExistence Density41 FirstSparseCut20258
open IntrinsicTriples208 AnchorCompletion38 SparseSmall39
open GradeWindow (cutoff firstSize lastSize)
open Width1360Window (fits upper)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

noncomputable def layer (F : Finset (Finset ℤ)) (c : ℤ) (r : ℕ) :=
  (CrookedMembers F).filter fun S => c∉S ∧ S.card=r

private def price (n t h : ℕ) := (h-1)*DegreeBudget n t
private def extra (n t h : ℕ) := (h-UniformNumeric84364.value t)*(n+1)
private def pivot (n : ℕ) :=
  min (lastSize n) (if n<437 then 35 else if n<529 then 36 else if n<613 then 37 else
    if n<661 then 38 else 39)

def ceiling (n : ℕ) :=
  min (lastSize n) (if n<553 then 35 else if n<593 then 36 else if n<669 then 37 else 38)

private def weight (n v : ℕ) := min (83*n/100) (UniformNumeric84364.value v)
private def check (n u v : ℕ) : Bool :=
  let d := u-1
  let h := weight n v
  decide (fits n n 1 h 0 (price n d h+extra n d h) ∧ (n+1)/2≤h ∧ 4≤v ∧ v≤u ∧ u≤46)
private def test (n : ℕ) : Bool :=
  check n (lastSize n) (pivot n) && check n (pivot n) (ceiling n)

private theorem ready {n : ℕ} (lo : 400≤n) (hi : n≤698) : test n=true := by
  have ok : (List.range' 400 299).all test=true := by
    iterate 29 (apply GradeRange.chunk 10; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact List.all_eq_true.mp ok n (List.mem_range'_1.mpr ⟨lo,by omega⟩)

/-- The saving in degree when the cutoff falls from r+1 to r pays for
a whole additional layer of N+1 crooked members. -/
private theorem increment {n h r : ℕ} (lo : 400≤n) (rate : 6*h≤5*n)
    (left : 7≤r) (right : r≤45) :
    price n r h + (h-UniformNumeric84364.value r)*(n+1) ≤ price n (r+1) h := by
  have tab : r+3≤UniformNumeric84364.value r :=
    (by decide +kernel : ∀ i∈Finset.Icc 7 45, i+3≤UniformNumeric84364.value i)
      r (Finset.mem_Icc.mpr ⟨left,right⟩)
  unfold price DegreeBudget
  rw [Finset.sum_range_succ,Nat.mul_add (h-1)]
  apply Nat.add_le_add_left
  by_cases free : h≤UniformNumeric84364.value r
  · rw [Nat.sub_eq_zero_of_le free,zero_mul]
    exact Nat.zero_le _
  apply le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left tab h))
  have hr : r+3≤h := by omega
  have base : r+2≤n := by omega
  have hl : 1≤h := by omega
  apply (Nat.cast_le (α:=ℤ)).mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hr,Nat.cast_sub hl,
    Nat.cast_sub (show 2≤n-r by omega),Nat.cast_sub (show r≤n by omega)]
  push_cast
  have a : (7:ℤ)≤r := by exact_mod_cast left
  have b : 6*(h:ℤ)≤5*n := by exact_mod_cast rate
  linarith only [a,b,Int.natCast_nonneg n,
    mul_nonneg (sub_nonneg.mpr a) (show (0:ℤ)≤n-h by omega)]

private theorem combine {A : Finset (Finset ℤ)} (p : Finset ℤ → Prop) [DecidablePred p]
    {h f g : ℕ}
    (a : h*(A.filter p).card ≤ (∑ S∈A.filter p,(Pool S).card)+f)
    (b : h*(A.filter (fun S => ¬p S)).card ≤ (∑ S∈A.filter (fun S => ¬p S),(Pool S).card)+g) :
    h*A.card ≤ (∑ S∈A,(Pool S).card)+(f+g) := by
  have t := Nat.add_le_add a b
  rw [←Nat.mul_add,Finset.card_filter_add_card_filter_not,add_add_add_comm,
    Finset.sum_filter_add_sum_filter_not] at t
  exact t

/-- Raising the charge on long sets makes a new cutoff v possible
even when the only known bound on the first cut is m < u. -/
private theorem step {N m u v : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F) (counter : B N<F.card)
    (cut : Cut N F m c T) (left : firstSize N<m) (right : m<u) (ok : check N u v=true) :
    ∃ r, m≤r ∧ r<v ∧ N+1<(layer F c r).card := by
  let h := weight N v
  let d := u-1
  have size : 7≤m := by unfold firstSize at left; split_ifs at left <;> omega
  have md : m≤d := by omega
  have ok : fits N N 1 h 0 (price N d h+extra N d h) ∧ (N+1)/2≤h ∧ 4≤v ∧ v≤u ∧ u≤46 :=
    of_decide_eq_true ok
  have cap : d≤45 := by omega
  have rate : 6*h≤5*N := by unfold h weight; omega
  have free {S : Finset ℤ} (hs : S∈CrookedMembers F) (size : v≤S.card) : h≤(Pool S).card := by
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp hs
    exact UniformCardPool20258.pool_floor (s:=v) (by omega : N≤2^18) (law.1 S mem)
      bad (by omega) (by omega) size (min_le_right ..)
  by_contra! thin
  have bill {r : ℕ} (mr : m≤r) (rd : r≤d) {A : Finset (Finset ℤ)}
      (sub : A ⊆ layer F c r) :
      h*A.card ≤ (∑ S∈A,(Pool S).card)+extra N r h := by
    by_cases high : v≤r
    · have each (S) (hs : S∈A) : h≤(Pool S).card := by
        obtain ⟨mem,_,sz⟩ := Finset.mem_filter.mp (sub hs)
        exact free mem (by omega)
      have full := Finset.sum_le_sum each
      rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm] at full
      exact full.trans (Nat.le_add_right ..)
    have few := (Finset.card_le_card sub).trans (thin r mr (by omega))
    have each (S) (hs : S∈A) : h ≤ (Pool S).card+(h-UniformNumeric84364.value r) := by
      obtain ⟨mem,_,sz⟩ := Finset.mem_filter.mp (sub hs)
      obtain ⟨inF,bad⟩ := Finset.mem_filter.mp mem
      have p := UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S inF)
        bad (by omega : 4≤r) (by omega) sz.ge le_rfl
      omega
    have q := Finset.sum_le_sum each
    rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
      Nat.mul_comm A.card h,Nat.mul_comm A.card] at q
    exact q.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ few) _)
  have paid (r : ℕ) (mr : m≤r) (rd : r≤d) {A : Finset (Finset ℤ)}
      (sub : A ⊆ CrookedMembers F) (short : ∀ S∈A, c∈S ∨ S.card<r) :
      h*A.card ≤ (∑ S∈A,(Pool S).card)+price N r h := by
    induction r, mr using Nat.le_induction generalizing A with
    | base =>
      have rooted (S) (hs : S∈A) : c∈S := by
        rcases short S hs with yes|small
        · exact yes
        by_contra miss
        obtain ⟨mem,bad⟩ := Finset.mem_filter.mp (sub hs)
        have sp : S∈SparseCrooked N 12 F :=
          actual_sparse_membership.mpr ⟨mem,bad,by have := cut.sparse; omega⟩
        exact (not_le.mpr small) (cut.minimum S sp miss)
      have inc : A⊆RootPart (CrookedMembers F) c :=
        fun S hs => Finset.mem_filter.mpr ⟨sub hs,rooted S hs⟩
      have few := MixedOmitter20258.actual_degree law (actual_sparse_membership.mp cut.omitter).1 cut.misses
      rw [cut.size] at few
      have each (S) (hs : S∈A) : 1≤(Pool S).card := by
        obtain ⟨mem,bad⟩ := Finset.mem_filter.mp (sub hs)
        exact GradeAvoiders.one_triple (by omega) (law.1 S mem) bad ⟨c,rooted S hs⟩
      have one := Finset.sum_le_sum each
      rw [Finset.sum_const,smul_eq_mul,mul_one] at one
      have pay := Nat.mul_le_mul_left (h-1) ((Finset.card_le_card inc).trans few)
      rw [Nat.sub_mul,one_mul] at pay
      unfold price
      omega
    | succ r mr ih =>
      let p := fun S : Finset ℤ => c∈S ∨ S.card<r
      have low := ih (by omega) ((Finset.filter_subset p A).trans sub)
        (fun _ hx => (Finset.mem_filter.mp hx).2)
      have rest : A.filter (fun S => ¬p S) ⊆ layer F c r := by
        intro S hs
        obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
        have no : c∉S := fun h => out (.inl h)
        have a := (short S mem).resolve_left no
        have b : ¬S.card<r := fun h => out (.inr h)
        exact Finset.mem_filter.mpr ⟨sub mem,no,by omega⟩
      exact (combine p low (bill mr (by omega) rest)).trans
        (Nat.add_le_add_left (increment lo rate (by omega) (by omega)) _)
  apply (not_le_of_gt counter)
  apply upper le_rfl le_rfl (by omega : 62≤N) law ok.1 (fun _ two => two) (by have := ok.2; omega)
  intro A sub
  let B := A.filter fun S => S.card≤d
  have mid : h*B.card ≤ (∑ S∈B,(Pool S).card)+(price N d h+extra N d h) := by
    let p := fun S : Finset ℤ => c∈S ∨ S.card<d
    have inc := (show B⊆A from Finset.filter_subset _ _).trans sub
    apply combine p (paid d md le_rfl ((Finset.filter_subset _ _).trans inc)
      (fun _ hx => (Finset.mem_filter.mp hx).2))
    apply bill md le_rfl
    intro S hs
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
    have a := (Finset.mem_filter.mp mem).2
    have b : ¬S.card<d := fun h => out (.inr h)
    exact Finset.mem_filter.mpr ⟨inc mem,fun h => out (.inl h),by omega⟩
  have big (S) (hs : S∈A.filter (fun S => ¬S.card≤d)) : h≤(Pool S).card := by
    obtain ⟨mem,long⟩ := Finset.mem_filter.mp hs
    exact free (sub mem) (by omega)
  have high := Finset.sum_le_sum big
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm] at high
  rw [zero_mul,add_zero]
  simpa only [Nat.add_zero] using combine (A:=A) (fun S => S.card≤d) mid
    (g:=0) (by simpa only [Nat.add_zero] using high)

/-- Two passes of the same estimate cut down both m and the first crowded layer. -/
theorem heavy {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F) (counter : B N<F.card)
    (cut : Cut N F m c T) (left : firstSize N<m) (right : m<lastSize N) :
    ∃ r, m≤r ∧ r<ceiling N ∧ N+1<(layer F c r).card := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (ready lo hi)
  obtain ⟨r,mr,rv,_⟩ := step lo hi law counter cut left right a
  exact step lo hi law counter cut left (mr.trans_lt rv) b

/-- Consequently two avoiders in this same layer intersect in at least
two points, with at least two points of each set outside the intersection. -/
theorem pair {N r : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (law : Legal (Ground N) F) (low : 4≤r) (many : N+1<(layer F c r).card) :
    ∃ S∈layer F c r, ∃ T∈layer F c r, 2≤(S∩T).card ∧ (S∩T).card≤r-2 := by
  by_contra none
  apply (not_le_of_gt many)
  exact GradeIncidence.layer low law
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    (fun _ hs => (Finset.mem_filter.mp hs).2.2) none

end JSP233.GradeLayers

module

public import Erdos272.Graded.N400.GradeRank
public import Erdos272.Certificates.N699.CenterGrid
public import Erdos272.Core.SmallKernel112

@[expose] public section
namespace JSP233.GradeWeight
open StarCompletion PrivatePairExistence FirstSparseCut20258 AnchorCompletion38 SparseSmall39
open IntrinsicTriples208 Density41
open CenterFill (fits upper)
open GradeWindow (firstSize lastSize)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def price (s : ℕ) := if 4≤s then UniformNumeric84364.value s else 1
def single (n m t : ℕ) := ((m-1)*t+1)*(n-2)
def double (n m v j : ℕ) :=
  j*(m*(n-2)-m.choose 2)+(v-j)*(v-j)*(n-2)

/-- Only the marginal losses are charged, even if the two short prefixes overlap. -/
def fee (n m t v h u : ℕ) :=
  let b := max (price m) (price v)
  (h-b)*u+(b-price v)*DegreeBudget n m+(price v-price t)*n

def test (n m t v h u : ℕ) : Prop := fits n n (max 1 (t-1)) h 0 (fee n m t v h u)
instance (n m t v h u : ℕ) : Decidable (test n m t v h u) := by unfold test; infer_instance

variable {N m t v h u : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

private theorem rooted (law : Legal (Ground N) F) (cut : Cut N F m c T)
    {A : Finset (Finset ℤ)} (sub : A⊆CrookedMembers F) :
    (A.filter fun S => S.card<m).card≤DegreeBudget N m := by
  have few := MixedOmitter20258.actual_degree law (actual_sparse_membership.mp cut.omitter).1 cut.misses
  rw [cut.size] at few
  apply (Finset.card_le_card _).trans few
  intro S hs
  obtain ⟨mem,sz⟩ := Finset.mem_filter.mp hs
  refine Finset.mem_filter.mpr ⟨sub mem,?_⟩
  by_contra miss
  obtain ⟨inside,bad⟩ := Finset.mem_filter.mp (sub mem)
  have sp : S∈SparseCrooked N 12 F := actual_sparse_membership.mpr
    ⟨inside,bad,by have := cut.sparse; omega⟩
  exact (not_le.mpr sz) (cut.minimum S sp miss)

/-- A common test for any minimum size, any prefix of at most N exceptions,
and any upper bound on the number of crooked members. -/
theorem obstruction (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (len : ∀ S∈F, t≤S.card)
    (small : v≤549) (few : ((CrookedMembers F).filter (fun S => S.card<v)).card≤N)
    (cap : (CrookedMembers F).card≤u) (rate : (N+1)/2≤h) : ¬test N m t v h u := by
  have mt := len T (actual_sparse_membership.mp cut.omitter).1
  have := cut.size
  have := cut.sparse
  intro ok
  apply not_le_of_gt bad
  apply upper le_rfl le_rfl (by omega : 62≤N) law ok
    (fun {S} hs two => by have := len S hs; omega) (by omega)
  intro A sub
  let b := max (price m) (price v)
  have point (S) (hs : S∈A) :
      h≤(Pool S).card+(h-b)+(if S.card<m then b-price v else 0)+
        (if S.card<v then price v-price t else 0) := by
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp (sub hs)
    have cost {i : ℕ} (top : i≤549) (sz : i≤S.card) : price i≤(Pool S).card := by
      unfold price
      split
      · exact UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S mem) out
          (by omega) top sz le_rfl
      exact GradeAvoiders.one_triple (by omega) (law.1 S mem) out
        (SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) mem)
    have p := cost (by omega) (len S mem)
    unfold b
    by_cases x : S.card<v
    · rw [ite_eq_left x]
      by_cases y : S.card<m
      · rw [ite_eq_left y]; omega
      have := cost (i:=m) (by omega) (by omega)
      omega
    have q := cost small (by omega)
    rw [ite_eq_right x]
    by_cases y : S.card<m
    · rw [ite_eq_left y]; omega
    have := cost (i:=m) (by omega) (by omega)
    omega
  have sum := Finset.sum_le_sum point
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.sum_filter,Finset.sum_const,
    smul_eq_mul,←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card h] at sum
  have p := Nat.mul_le_mul_right (h-b) ((Finset.card_le_card sub).trans cap)
  have q := Nat.mul_le_mul_right (b-price v) (rooted law cut sub)
  have r := Nat.mul_le_mul_right (price v-price t)
    ((Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans few)
  rw [Nat.mul_comm u] at p
  rw [Nat.mul_comm (DegreeBudget N m)] at q
  rw [Nat.mul_comm N] at r
  simp only [fee,zero_mul,add_zero]
  unfold b at *
  omega

theorem limit (lo : 400≤N) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) {P : Finset ℤ} (mem : P∈F) :
    (CrookedMembers F).card≤single N m P.card :=
  TwoTransversals20258.actual_member (by omega : 2≤N) (by have := cut.sparse; omega : m+1≤N)
    law mem (SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) mem) cut.crooked

/-- A minimum transversal can be chosen among the actual members.
The cut rules out both a singleton and the empty set. -/
theorem minimum (law : Legal (Ground N) F) (bad : B N<F.card) (cut : Cut N F m c T) :
    ∃ P∈F, 2≤P.card ∧ P.card≤m ∧ ∀ S∈F, P.card≤S.card := by
  have ht := (actual_sparse_membership.mp cut.omitter).1
  obtain ⟨P,hp,least⟩ := Finset.exists_min_image F Finset.card ⟨T,ht⟩
  obtain ⟨x,hx⟩ := SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) hp
  obtain ⟨Q,hq,miss,_⟩ := cut.crooked x (law.1 P hp hx)
  have pos := Finset.card_pos.mpr (isAP_nonempty (law.2 P hp Q (Finset.mem_filter.mp hq).1
    (by rintro rfl; exact miss hx)))
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left,fun eq => miss (Finset.mem_inter.mp (eq ▸ hx)).2⟩ : P∩Q ⊂ P)
  exact ⟨P,hp,by omega,(least T ht).trans cut.size.le,least⟩

private theorem crossing (lo : 400≤N) (law : Legal (Ground N) F)
    (cut : Cut N F m c T)
    (large : N<((CrookedMembers F).filter (fun S => S.card≤v)).card) :
    ∃ j, 2≤j ∧ j≤max 2 (v-2) ∧ (CrookedMembers F).card≤double N m v j := by
  obtain ⟨P,hp,Q,hq,l,r,_⟩ := GradeRank.pair (r:=max 4 v) (by omega) law
    (Finset.filter_subset _ _) (fun _ hs => ((Finset.mem_filter.mp hs).2).trans (le_max_right ..))
    large (by omega)
  obtain ⟨p,lp⟩ := Finset.mem_filter.mp hp
  obtain ⟨q,lq⟩ := Finset.mem_filter.mp hq
  have ne := Finset.card_pos.mp (show 0<(P∩Q).card by omega)
  have cap := TwoTransversals20258.actual_two (by omega : 2≤N)
    (by have := cut.sparse; omega : m+1≤N) law
    (Finset.mem_filter.mp p).1 (ne.mono Finset.inter_subset_left)
    (Finset.mem_filter.mp q).1 (ne.mono Finset.inter_subset_right) cut.crooked
  refine ⟨(P∩Q).card,l,by omega,cap.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)⟩
  have a := Finset.card_sdiff_add_card_inter P Q
  have b := Finset.card_sdiff_add_card_inter Q P
  rw [Finset.inter_comm Q P] at b
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The numeric constraints retain a choice of both weights and short prefixes. -/
def Possible (n m r : ℕ) (F : Finset (Finset ℤ)) : Prop :=
  ∃ t v j, 2≤t ∧ t≤m ∧ t≤v ∧ v≤r ∧ 2≤j ∧ j≤max 2 (v-2) ∧
    (∀ S∈F, t≤S.card) ∧ ((CrookedMembers F).filter (fun S => S.card<v)).card≤n ∧
    ∀ a b h, a≤t → b≤v → (n+1)/2≤h →
      ¬test n m a b h (min (single n m t) (double n m v j))

theorem necessary {r : ℕ} (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T)
    (top : r≤549) (many : N+1<(GradeLayers.layer F c r).card) : Possible N m r F := by
  obtain ⟨P,hp,two,small,least⟩ := minimum law bad cut
  let crowd (i : ℕ) := N<((CrookedMembers F).filter (fun S => S.card ≤ i)).card
  have big : crowd r := by
    apply lt_of_lt_of_le (show N<(GradeLayers.layer F c r).card by omega)
    apply Finset.card_le_card
    intro S hs
    obtain ⟨mem,_,sz⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨mem,sz.le⟩
  have ex : ∃ i, crowd i := ⟨r,big⟩
  let v := Nat.find ex
  have vr : v≤r := Nat.find_min' ex big
  have hv : crowd v := Nat.find_spec ex
  obtain ⟨S,hs⟩ := Finset.card_pos.mp ((show 0<N by omega).trans hv)
  obtain ⟨mem,sv⟩ := Finset.mem_filter.mp hs
  have tv := (least S (Finset.mem_filter.mp mem).1).trans sv
  obtain ⟨j,l,u,cap⟩ := crossing lo law cut hv
  have few : ((CrookedMembers F).filter (fun S => S.card<v)).card≤N := by
    have prev : ¬crowd (v-1) := Nat.find_min ex (by change v-1<v; omega)
    apply le_trans _ (not_lt.mp prev)
    apply Finset.card_le_card
    intro R hr
    obtain ⟨inside,short⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨inside,by omega⟩
  refine ⟨P.card,v,j,two,small,tv,vr,l,u,least,few,?_⟩
  intro a b h at' bv rate
  apply obstruction lo hi law bad cut (fun S hs => at'.trans (least S hs)) (by omega)
    _ (le_min (limit lo law bad cut hp) cap) rate
  apply le_trans _ few
  apply Finset.card_le_card
  intro R hr
  obtain ⟨inside,short⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨inside,short.trans_le bv⟩

end JSP233.GradeWeight

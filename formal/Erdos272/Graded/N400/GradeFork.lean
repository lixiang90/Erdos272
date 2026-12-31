module

public import Erdos272.Graded.N400.GradePacking
public import Erdos272.Graded.N400.GradeOverlap

@[expose] public section
namespace JSP233.GradeFork
open StarCompletion GradeWindow FirstSparseCut20258 GradeMass GradePacking
open SourceBridge208 PrivatePairExistence Density41 SparseSmall39
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

def peak (a b : ℕ) (f : ℕ → ℕ) :=
  ((List.range' a (b-a)).map f).foldr max 0

theorem beneath {a b i : ℕ} (f : ℕ → ℕ) (lo : a≤ i) (hi : i<b) :
    f i≤peak a b f := by
  have aux (xs : List ℕ) (h : f i∈xs) : f i≤xs.foldr max 0 := by
    induction xs with
    | nil => simp at h
    | cons x xs ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with e|h
      · exact e.le.trans (le_max_left ..)
      exact (ih h).trans (le_max_right ..)
  exact aux _ (List.mem_map.mpr ⟨i,List.mem_range'_1.mpr ⟨lo,by omega⟩,rfl⟩)

/-- On erasing c, either a short member hits some but not all of
the shortest member, or the latter misses both members of a large pair.
It can then serve as a short second transversal on their intersection. -/
def rooted (n m t v k : ℕ) := rows n 1 m + max
  (peak 1 (t-1) (joint n (v-1) (t-1) (v-1)))
  (peak (k-1) (v-1) (joint n (t-1) (v-1) (v-1)))

def limit (n m t v k : ℕ) (hit : Bool) :=
  if v=m then PrefixCost.ordinary n m t
  else if hit then rooted n m t v k else peak 1 t (joint n v t v)

def allowance (n m t k : ℕ) (hit : Bool) :=
  if hit then threshold n m t k else n

variable {N m t k v : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {P T : Finset ℤ}

private theorem crowded (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hi : N≤720) (ok : k=4 ∨ k=5) (len : kept k<t) (tv : t≤v) (vm : v<m)
    (least : ∀ S∈F, t≤S.card) (hp : P∈F) (size : P.card=t)
    (sub : A⊆CrookedMembers F) (root : ∀ S∈A, c∈S) (top : ∀ S∈A, S.card≤v)
    (many : allowance N m t k (decide (c∈P))<A.card) :
    mass F≤limit N m t v k (decide (c∈P)) := by
  have mt := cut.sparse
  have two : 2≤t := by unfold kept at len; split at len <;> omega
  have inc : A⊆F := sub.trans (Finset.filter_subset _ _)
  have good (S) (hs : S∈F) := meets_of_mem law hs (Finset.card_pos.mp (by have := least S hs; omega))
  have big : N<A.card := by unfold allowance threshold at many; split at many <;> omega
  have miss (x) (ne : x≠c) : ∃ S∈A, x∉S := by
    by_contra! no
    have b := skip law sub root ne
    rw [Finset.filter_true_of_mem no] at b
    omega
  unfold limit
  rw [ite_eq_right vm.ne]
  by_cases key : c∈P
  swap
  · simp only [decide_eq_false key,Bool.false_eq_true,ite_false]
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<P.card by omega)
    obtain ⟨S,hs,out⟩ := miss x (fun e => key (e ▸ hx))
    have lt := Finset.card_lt_card (show P∩S ⊂ P from
      ⟨Finset.inter_subset_left,fun h => out (Finset.mem_inter.mp (h hx)).2⟩)
    have pos := Finset.card_pos.mpr (good S (inc hs) P hp)
    refine le_trans ?_ (beneath _ (show 1≤(P∩S).card from pos) (by omega : (P∩S).card<t))
    apply split_pair hi law (law.1 _ hp) (law.1 _ (inc hs)) (good P hp) (good S (inc hs))
      size.le (top S hs) (by omega)
    intro y hy
    obtain ⟨U,hu,no⟩ := miss y (fun e => key (e ▸ (Finset.mem_inter.mp hy).1))
    exact ⟨U,law.1 U (inc hu),no,top U hu,good U (inc hu)⟩
  simp only [decide_eq_true key,ite_true]
  simp only [decide_eq_true key,allowance,ite_true] at many
  let D := Avoiders F c
  have subD : D⊆F := Finset.filter_subset _ _
  have leg : Legal (Ground N) D :=
    ⟨fun S hs => law.1 S (subD hs),fun S hs U hu => law.2 S (subD hs) U (subD hu)⟩
  have hit (V) (hv : V∈F) : meets D (V.erase c) := by
    intro S hs
    obtain ⟨y,hy⟩ := good V hv S (subD hs)
    obtain ⟨s,r⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨s,Finset.mem_erase.mpr
      ⟨by rintro rfl; exact (Finset.mem_filter.mp hs).2 s,r⟩⟩⟩
  have er (V) (hv : V∈F) : V.erase c⊆Ground N := (Finset.erase_subset ..).trans (law.1 V hv)
  have small (V) (hv : V∈A) : (V.erase c).card≤v-1 := by
    rw [Finset.card_erase_of_mem (root V hv)]
    exact Nat.sub_le_sub_right (top V hv) 1
  have paid : mass F≤rows N 1 m+mass D := by
    let f := fun S => min 5 (Defect S)
    have ht := (actual_sparse_membership.mp cut.omitter).1
    have cost := ShortPanel.sharp_five law (Finset.filter_subset (fun S => c∈S) F)
      hi (law.1 _ ht) cut.misses (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun _ hs => good T ht _ (Finset.mem_filter.mp hs).1) cut.size.le
    change (∑ S∈F,f S)≤_
    rw [←Finset.sum_filter_add_sum_filter_not F (fun S => c∈S) f]
    apply Nat.add_le_add _ le_rfl
    simpa only [rows, Nat.choose_eq_zero_of_lt (by decide : 1<2),Nat.zero_mul,Nat.one_mul,
      Nat.sub_zero] using cost
  refine paid.trans (Nat.add_le_add le_rfl ?_)
  let X := P.erase c
  have sx : X.card=t-1 := by unfold X; rw [Finset.card_erase_of_mem key,size]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<X.card by omega)
  obtain ⟨S,hs,U,hu,xs,xu,ne,large⟩ := large_pair law cut sub root ok len
    (fun V hv => least V (inc hv)) (Finset.mem_erase.mp hx).1 many
  by_cases common : ∃ V∈A, x∉V ∧ (X∩V.erase c).Nonempty
  · obtain ⟨V,hv,out,meet⟩ := common
    have lt := Finset.card_lt_card (show X∩V.erase c ⊂ X from ⟨Finset.inter_subset_left,
      fun h => out (Finset.mem_erase.mp (Finset.mem_inter.mp (h hx)).2).2⟩)
    apply le_max_of_le_left
    refine le_trans ?_ (beneath _ (Finset.card_pos.mpr meet) (lt.trans_eq sx))
    apply split_pair hi leg (er P hp) (er V (inc hv)) (hit P hp) (hit V (inc hv))
      sx.le (small V hv) (by omega)
    intro y hy
    obtain ⟨W,hw,out⟩ := miss y (Finset.mem_erase.mp (Finset.mem_inter.mp hy).1).1
    exact ⟨W.erase c,er W (inc hw),fun h => out (Finset.mem_erase.mp h).2,
      small W hw,hit W (inc hw)⟩
  have card : (S.erase c∩U.erase c).card=(S∩U).card-1 := by
    rw [show S.erase c∩U.erase c=(S∩U).erase c by ext; simp; tauto]
    exact Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨root S hs,root U hu⟩)
  have lt : (S∩U).card<S.card := by
    by_contra! ge
    have ap := law.2 S (inc hs) U (inc hu) ne
    rw [Finset.eq_of_subset_of_card_le Finset.inter_subset_left ge] at ap
    exact (Finset.mem_filter.mp (sub hs)).2 ap
  have bound := top S hs
  apply le_max_of_le_right
  refine le_trans ?_ (beneath _ (show k-1≤(S.erase c∩U.erase c).card by omega) (by omega))
  apply split_pair hi leg (er S (inc hs)) (er U (inc hu)) (hit S (inc hs)) (hit U (inc hu))
    (small S hs) (small U hu) (by omega)
  intro y hy
  exact ⟨X,er P hp,fun h => common ⟨S,hs,xs,y,Finset.mem_inter.mpr ⟨h,(Finset.mem_inter.mp hy).1⟩⟩,
    sx.le,hit P hp⟩

/-- Stop at the first crowded short layer, or at the original cut if none
exists. Only the strictly earlier prefix pays the higher price. -/
theorem witness (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hi : N≤720) (ok : k=4 ∨ k=5) (len : kept k<t) (tm : t≤m)
    (least : ∀ S∈F, t≤S.card) (hp : P∈F) (size : P.card=t) :
    let hit := decide (c∈P)
    ∃ v, t≤v ∧ v≤m ∧ (before F v).card≤allowance N m t k hit ∧
      (before F m).card≤DegreeBudget N (if hit then m else t) ∧
      mass F≤limit N m t v k hit := by
  let hit := decide (c∈P)
  let cap := allowance N m t k hit
  have stop : ∃ v, t≤v ∧ (m≤v ∨ cap<(before F (v+1)).card) :=
    ⟨m,tm,.inl le_rfl⟩
  let v := Nat.find stop
  have tv : t≤v := (Nat.find_spec stop).1
  have vm : v≤m := Nat.find_min' stop ⟨tm,.inl le_rfl⟩
  have root (S) (hs : S∈before F m) : c∈S := by
    obtain ⟨mem,sm⟩ := Finset.mem_filter.mp hs
    obtain ⟨hf,crooked⟩ := Finset.mem_filter.mp mem
    by_contra miss
    exact (not_le.mpr sm) (cut.minimum S
      (actual_sparse_membership.mpr ⟨hf,crooked,by have := cut.sparse; omega⟩) miss)
  refine ⟨v,tv,vm,?_,?_,?_⟩
  · by_cases eq : v=t
    · have empty : before F v=∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro S hs
        obtain ⟨mem,sm⟩ := Finset.mem_filter.mp hs
        have := least S (Finset.mem_filter.mp mem).1
        omega
      rw [empty,Finset.card_empty]; exact Nat.zero_le _
    by_contra! many
    apply Nat.find_min stop (show v-1<v by omega)
    exact ⟨by omega,.inr (by rw [Nat.sub_add_cancel (by omega : 1≤v)]; exact many)⟩
  · have inc : before F m⊆RootPart (CrookedMembers F) c :=
      fun S hs => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,root S hs⟩
    apply (Finset.card_le_card inc).trans
    by_cases hc : c∈P
    · simpa only [decide_eq_true hc,ite_true,cut.size] using
        MixedOmitter20258.actual_degree law (actual_sparse_membership.mp cut.omitter).1 cut.misses
    simpa only [decide_eq_false hc,Bool.false_eq_true,ite_false,size] using
      MixedOmitter20258.actual_degree law hp hc
  · rcases vm.eq_or_lt with e|lt
    · rw [limit,ite_eq_left e]
      have two : 2≤P.card := by unfold kept at len; split at len <;> omega
      exact PrefixCost.simple law cut hi hp two size.le tm (Finset.Subset.refl _)
    apply crowded (A:=before F (v+1)) law cut hi ok len tv lt least hp size
      (Finset.filter_subset _ _)
    · intro S hs
      obtain ⟨mem,sm⟩ := Finset.mem_filter.mp hs
      exact root S (Finset.mem_filter.mpr ⟨mem,by omega⟩)
    · exact fun S hs => Nat.le_of_lt_succ (Finset.mem_filter.mp hs).2
    exact (Nat.find_spec stop).2.resolve_left (not_le.mpr lt)

end JSP233.GradeFork

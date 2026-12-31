module

public import Erdos272.Graded.N318.GradeTrioSlope
import all Erdos272.Graded.N318.GradeTrioSlope
import all Erdos272.Graded.N400.GradeDensePrefix

@[expose] public section
namespace JSP233.GradeTrio
open StarCompletion GradeWindow GradeMass GradeBlock GradePacking GradeRelay
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open GradeBelow (cost pairCost)
open GradeArcs (combined)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {N m v p q a b : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {P Q T J K : Finset ℤ}

/-- A pair with a moderately large intersection already gives the bound.
For a very large one, find a second intersection avoiding a nonroot point
of a smallest such intersection, and pay the two exceptions only once. -/
theorem dense {t : ℕ} (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (small : v<m) (big : 7≤v) (short : v≤14)
    (len : 4<t) (least : ∀ S∈F,t≤S.card)
    (many : threshold N m t 4<(before F (v+1)).card) :
    mass F≤top N m v := by
  let A := before F (v+1)
  have sparse := cut.sparse
  have sub : A⊆CrookedMembers F := Finset.filter_subset _ _
  have inc : A⊆F := sub.trans (Finset.filter_subset _ _)
  have size (S) (h : S∈A) : S.card≤v := Nat.le_of_lt_succ (Finset.mem_filter.mp h).2
  have root (S) (h : S∈A) : c∈S := by
    have ht := size S h
    by_contra no
    have := cut.minimum S (actual_sparse_membership.mpr
      ⟨inc h,(Finset.mem_filter.mp (sub h)).2,by omega⟩) no
    omega
  have total : N<A.card := (show N≤threshold N m t 4 from Nat.le_add_right _ _).trans_lt many
  have miss : Miss F c v := by
    intro x hx
    by_contra! all
    have cap := skip law sub root hx
    have through (S) (h : S∈A) : x∈S := by
      by_contra no
      exact (size S h).not_gt (all S (inc h) (root S h) no)
    rw [Finset.filter_true_of_mem through] at cap
    omega
  by_contra! price
  let ok := fun J : Finset ℤ => c∈J ∧ v-2≤J.card ∧ J.card<v ∧ Cover N F J (tails N (v-J.card) (v-J.card))
  have find (x : ℤ) (hx : x≠c) : ∃ J : Finset ℤ,ok J ∧ x∉J := by
    obtain ⟨P,hp,Q,hq,out,_,ne,large⟩ := large_pair law cut sub root (Or.inl rfl)
      (by exact len : kept 4<t) (fun _ h => least _ (inc h)) hx many
    have a := size P hp
    have b := size Q hq
    have lt := proper law (sub hp) (sub hq) ne
    have cp := root P hp
    have cq := root Q hq
    have mid : v-2≤(P∩Q).card := by
      by_contra! fail
      have z := two hi law cut small miss (exact_cover law (inc hp) ⟨c,cp⟩)
        (exact_cover law (inc hq) ⟨c,cq⟩) cp cq
        (by omega : P.card≤v-1+1) (by omega : Q.card≤v-1+1) (by omega)
      have eq : (P.erase c∩Q.erase c).card=(P∩Q).card-1 := by
        rw [show P.erase c∩Q.erase c=(P∩Q).erase c by ext; simp; tauto,
          Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨cp,cq⟩)]
      have bill := bounded (d:=0) (e:=0) (i:=(P.erase c∩Q.erase c).card) lo big short
        (.inl ⟨rfl,rfl,by omega,by omega⟩)
      simp only [sumCost,Nat.sub_zero] at bill
      unfold top at price
      omega
    refine ⟨P∩Q,⟨Finset.mem_inter.mpr ⟨cp,cq⟩,mid,by omega,
      Finset.inter_subset_left.trans (law.1 P (inc hp)),?_⟩,fun h => out (Finset.mem_inter.mp h).1⟩
    exact split hi law (Finset.Subset.refl _) (law.1 P (inc hp)) (law.1 Q (inc hq))
      (meets_of_mem law (inc hp) ⟨c,cp⟩) (meets_of_mem law (inc hq) ⟨c,cq⟩) a b (by omega)
  have first : ∃ J,ok J ∧ ∀ K,ok K → J.card≤K.card := by
    by_cases h : ∃ J,ok J ∧ J.card=v-2
    · obtain ⟨J,hj,sj⟩ := h
      exact ⟨J,hj,fun K hk => sj.le.trans hk.2.1⟩
    obtain ⟨J,hj,_⟩ := find (c+1) (by omega)
    refine ⟨J,hj,?_⟩
    intro K hk
    have : K.card≠v-2 := fun e => h ⟨K,hk,e⟩
    have := hk.2.1
    have := hj.2.2.1
    omega
  obtain ⟨J,⟨cj,jl,ju,hj⟩,minimum⟩ := first
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(J.erase c).card by rw [Finset.card_erase_of_mem cj];omega)
  obtain ⟨K,hk,no⟩ := find x (Finset.mem_erase.mp hx).1
  have cmp := minimum K hk
  obtain ⟨ck,kl,ku,hk⟩ := hk
  have lt : (J.erase c∩K.erase c).card<(J.erase c).card :=
    Finset.card_lt_card ⟨Finset.inter_subset_left,fun h =>
      no (Finset.mem_erase.mp (Finset.mem_inter.mp (h hx)).2).2⟩
  rw [Finset.card_erase_of_mem cj] at lt
  have z := two hi law cut small miss hj hk cj ck (by omega : J.card≤v-1-(v-J.card)+1)
    (by omega : K.card≤v-1-(v-K.card)+1) (by omega)
  have bill := bounded (d:=v-J.card) (e:=v-K.card) (i:=(J.erase c∩K.erase c).card) lo big short
    (.inr ⟨by omega,by omega,by omega,by omega⟩)
  unfold sumCost at bill
  unfold top at price
  omega

end JSP233.GradeTrio

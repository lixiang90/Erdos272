module

public import Erdos272.Graded.N318.GradeThirdArcs
public import Erdos272.Graded.N400.GradeVacant
import all Erdos272.Graded.N400.GradeVacant

@[expose] public section
namespace JSP233.GradeTern
open StarCompletion GradeWindow GradeMass GradeBlock GradePacking GradeRelay
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {N m v p q a b : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {P Q T J K : Finset ℤ}

/-- For small differences, it pays to charge each ordered pair individually. -/
theorem disjointCost (hi : N≤338) (law : Legal (Ground N) F) (sub : A⊆F)
    (left : meets A P) (right : meets A Q) (apart : Disjoint P Q)
    (ps : P.card≤p) (qs : Q.card≤q) :
    three A≤p*q*(N+19) := by
  let M := P ×ˢ Q
  let mark := fun u : ℤ × ℤ => fun S : Finset ℤ => u.1∈S ∧ u.2∈S
  have cap (u) (hu : u∈M) : three (A.filter (mark u))≤N+19 := by
    have inc : A.filter (mark u)⊆F := (Finset.filter_subset _ _).trans sub
    have legal : Legal (Ground N) (A.filter (mark u)) :=
      ⟨fun S h => law.1 S (inc h),fun S h V k => law.2 S (inc h) V (inc k)⟩
    have h (U) (hU : U∈A.filter (mark u)) := (Finset.mem_filter.mp hU).2
    obtain ⟨l,r⟩ := Finset.mem_product.mp hu
    have ne : u.1≠u.2 := by intro e; exact Finset.disjoint_left.mp apart l (e.symm ▸ r)
    have line {x y : ℤ} (lt : x<y) (l : ∀ U∈A.filter (mark u),x∈U)
        (r : ∀ U∈A.filter (mark u),y∈U) : three (A.filter (mark u))≤N+19 := by
      have z := GradeThird.pair_mass legal lt l r hi (Finset.empty_subset _) (fun _ _ => by simp)
      have exc : SpikeWeight.extra (y-x).toNat GradeThird.spikes≤6 := by
        simp [GradeThird.spikes,SpikeWeight.extra]
        split_ifs <;> omega
      unfold three
      omega
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact line lt (fun U k => (h U k).1) (fun U k => (h U k).2)
    exact line lt (fun U k => (h U k).2) (fun U k => (h U k).1)
  have up := Finset.sum_le_sum cap
  rw [Finset.sum_const,smul_eq_mul] at up
  have card : M.card≤p*q := by rw [show M=P ×ˢ Q from rfl,Finset.card_product];exact Nat.mul_le_mul ps qs
  refine le_trans ?_ (up.trans (Nat.mul_le_mul_right _ card))
  unfold three
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun S hs => ?_
  obtain ⟨x,hx⟩ := left S hs
  obtain ⟨y,hy⟩ := right S hs
  obtain ⟨l,i⟩ := Finset.mem_inter.mp hx
  obtain ⟨r,j⟩ := Finset.mem_inter.mp hy
  have mem : (x,y)∈M := Finset.mem_product.mpr ⟨i,j⟩
  exact le_trans (le_of_eq (ite_eq_left (show mark (x,y) S from ⟨l,r⟩)).symm)
    (Finset.single_le_sum (f:=fun t => if mark t S then min 3 (Defect S) else 0)
      (fun _ _ => Nat.zero_le _) mem)

def tails (n p q : ℕ) := min (cost n p q) (p*q*(n+19))

theorem split (hi : N≤338) (law : Legal (Ground N) F) (sub : A⊆F)
    (i : P⊆Ground N) (u : Q⊆Ground N) (left : meets A P) (right : meets A Q)
    (ps : P.card≤p) (qs : Q.card≤q) (pn : p≤N) :
    three (A.filter fun S => ¬(S∩(P∩Q)).Nonempty)≤tails N (p-(P∩Q).card) (q-(P∩Q).card) := by
  let J := P∩Q
  let D := A.filter fun S => ¬(S∩J).Nonempty
  have away (V) (hit : meets A V) : meets D (V\J) := by
    intro S hs
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨z,hz⟩ := hit S mem
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨a,Finset.mem_sdiff.mpr ⟨b,fun e =>
      out ⟨z,Finset.mem_inter.mpr ⟨a,e⟩⟩⟩⟩⟩
  have bound : three D≤cost N (p-J.card) (q-J.card) := by
    apply table hi law ((Finset.filter_subset _ _).trans sub) (Finset.sdiff_subset.trans i)
      (away P left) ((Finset.card_sdiff_of_subset Finset.inter_subset_left).le.trans
        (Nat.sub_le_sub_right ps _)) (by omega)
    intro z hz
    refine ⟨Q\J,Finset.sdiff_subset.trans u,?_,
      (Finset.card_sdiff_of_subset Finset.inter_subset_right).le.trans
        (Nat.sub_le_sub_right qs _),away Q right⟩
    exact fun h => (Finset.mem_sdiff.mp hz).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp h).1⟩)
  refine le_min bound (disjointCost hi law ((Finset.filter_subset _ _).trans sub)
    (away P left) (away Q right) ?_ ?_ ?_)
  · refine Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 ?_
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩
  · exact (Finset.card_sdiff_of_subset Finset.inter_subset_left).le.trans (Nat.sub_le_sub_right ps _)
  exact (Finset.card_sdiff_of_subset Finset.inter_subset_right).le.trans (Nat.sub_le_sub_right qs _)

def joint (n r p q k : ℕ) := cost n k r+tails n (p-k) (q-k)

theorem two (hi : N≤338) (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (small : v<m) (miss : Miss F c v)
    (hj : Cover3 N F J a) (hk : Cover3 N F K b) (cj : c∈J) (ck : c∈K)
    (sj : J.card≤p+1) (sk : K.card≤q+1) (pn : p≤N) :
    three F≤cost N 1 m+joint N (v-1) p q (J.erase c∩K.erase c).card+a+b := by
  have sparse := cut.sparse
  let D := F.filter fun S => c∉S ∧ (S∩J).Nonempty ∧ (S∩K).Nonempty
  have sub : D⊆F := Finset.filter_subset _ _
  have erase {S U} (hs : S∈D) (hit : (S∩U).Nonempty) : (S∩U.erase c).Nonempty := by
    obtain ⟨x,hx⟩ := hit
    obtain ⟨i,j⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨i,Finset.mem_erase.mpr
      ⟨by rintro rfl; exact (Finset.mem_filter.mp hs).2.1 i,j⟩⟩⟩
  let k := (J.erase c∩K.erase c).card
  have inside : three D≤joint N (v-1) p q k := by
    have left : (J.erase c).card≤p := by rw [Finset.card_erase_of_mem cj]; omega
    have right : (K.erase c).card≤q := by rw [Finset.card_erase_of_mem ck]; omega
    have tail := split hi law sub ((Finset.erase_subset c J).trans hj.inside)
      ((Finset.erase_subset c K).trans hk.inside) (fun _ h => erase h (Finset.mem_filter.mp h).2.2.1)
      (fun _ h => erase h (Finset.mem_filter.mp h).2.2.2) left right pn
    unfold joint three
    rw [←Finset.sum_filter_add_sum_filter_not D (fun S => (S∩(J.erase c∩K.erase c)).Nonempty)]
    apply Nat.add_le_add _ tail
    apply table hi law ((Finset.filter_subset _ _).trans sub)
      (Finset.inter_subset_left.trans ((Finset.erase_subset c J).trans hj.inside))
      (fun _ h => (Finset.mem_filter.mp h).2) le_rfl
      (((Finset.card_le_card Finset.inter_subset_left).trans left).trans pn)
    intro x hx
    obtain ⟨U,h,cU,xU,len⟩ := miss x (Finset.mem_erase.mp (Finset.mem_inter.mp hx).1).1
    exact ⟨_,(Finset.erase_subset ..).trans (law.1 U h),fun e => xU (Finset.mem_erase.mp e).2,
      by rw [Finset.card_erase_of_mem cU]; omega,
      fun _ hu => erase (Finset.mem_filter.mp hu).1
        (meets_of_mem law h ⟨c,cU⟩ _ (sub (Finset.mem_filter.mp hu).1))⟩
  have ht := (actual_sparse_membership.mp cut.omitter).1
  have root : three (F.filter fun S => c∈S)≤cost N 1 m := by
    have h := GradeThird.second law (Finset.filter_subset (fun S => c∈S) F)
      (by omega) (law.1 _ ht) cut.misses cut.size.le (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h => meets_of_mem law ht (Finset.card_pos.mp (by rw [cut.size]; omega)) _
        (Finset.mem_filter.mp h).1) (Finset.empty_subset _) (fun _ _ => by simp)
    simpa [cost,three] using h
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add root inside) hj.cost) hk.cost)
  unfold three D
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro V hv
  by_cases i : c∈V <;> by_cases j : (V∩J).Nonempty <;> by_cases e : (V∩K).Nonempty <;> simp [i,j,e]

end JSP233.GradeTern

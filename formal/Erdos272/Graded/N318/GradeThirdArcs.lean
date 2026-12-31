module

public import Erdos272.Graded.N400.GradeTier
public import Erdos272.Graded.N318.GradeThirdDual
import all Erdos272.Graded.N318.GradeThirdDual

@[expose] public section
namespace JSP233.GradeTern
open StarCompletion GradeWindow GradeMass GradePacking GradeBlock
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39

open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {N m d : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {P Q T J K : Finset ℤ}

structure Cover3 (N : ℕ) (F : Finset (Finset ℤ)) (J : Finset ℤ) (d : ℕ) : Prop where
  inside : J⊆Ground N
  cost : three (F.filter fun V => ¬(V∩J).Nonempty)≤d

theorem of5 (h : Cover N F J d) : Cover3 N F J d :=
  ⟨h.inside,(le_mass _).trans h.cost⟩

theorem exact3 (law : Legal (Ground N) F) (hp : P∈F) (pos : P.Nonempty) :
    Cover3 N F P 0 := of5 (exact_cover law hp pos)

/-- Members missing the intersection must hit both differences. -/
theorem separate (hi : N≤338) (law : Legal (Ground N) F) (hp : P∈F) (hq : Q∈F)
    (np : P.Nonempty) (nq : Q.Nonempty) (pd : P.card≤(P∩Q).card+d)
    (qd : Q.card≤(P∩Q).card+d) (dn : d≤N) : Cover3 N F (P∩Q) (cost N d d) := by
  let D := F.filter fun V => ¬(V∩(P∩Q)).Nonempty
  let X := P\(P∩Q)
  let Y := Q\(P∩Q)
  have hit (W) (h : meets F W) : meets D (W\(P∩Q)) := by
    intro V hv
    obtain ⟨v,out⟩ := Finset.mem_filter.mp hv
    obtain ⟨x,hx⟩ := h V v
    obtain ⟨i,j⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨i,Finset.mem_sdiff.mpr
      ⟨j,fun e => out ⟨x,Finset.mem_inter.mpr ⟨i,e⟩⟩⟩⟩⟩
  have small : X.card≤d := (Finset.card_sdiff_of_subset Finset.inter_subset_left).le.trans
    (Nat.sub_le_iff_le_add'.mpr pd)
  have other : Y.card≤d := (Finset.card_sdiff_of_subset Finset.inter_subset_right).le.trans
    (Nat.sub_le_iff_le_add'.mpr qd)
  refine ⟨Finset.inter_subset_left.trans (law.1 _ hp),?_⟩
  apply table hi law (Finset.filter_subset _ _)
    (show X⊆Ground N from Finset.sdiff_subset.trans (law.1 _ hp))
    (hit _ (meets_of_mem law hp np)) small dn
  intro x hx
  refine ⟨Y,Finset.sdiff_subset.trans (law.1 _ hq),?_,other,hit _ (meets_of_mem law hq nq)⟩
  exact fun hy => (Finset.mem_sdiff.mp hx).2
    (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩)

def combined (n m p q j : ℕ) := cost n j m+pairCost n p q j

theorem unionCost {a b p q : ℕ} (hi : N≤338) (hm : 0<m)
    (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (hj : Cover3 N F J a) (hk : Cover3 N F K b)
    (pj : J.card≤p) (qk : K.card≤q) (pn : p≤N) :
    three F≤combined N m p q (J∩K).card+a+b := by
  let D := F.filter fun V => (V∩J).Nonempty ∧ (V∩K).Nonempty
  have sub : D⊆F := Finset.filter_subset _ _
  have both : three D≤combined N m p q (J∩K).card := by
    refine le_trans (split_mass hi law sub hj.inside hk.inside
      (fun _ h => (Finset.mem_filter.mp h).2.1) (fun _ h => (Finset.mem_filter.mp h).2.2)
      pj qk pn) (Nat.add_le_add_right ?_ _)
    exact covered hi law cut hm ((Finset.filter_subset _ _).trans sub)
      (Finset.inter_subset_left.trans hj.inside) (fun _ h => (Finset.mem_filter.mp h).2)
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add both hj.cost) hk.cost)
  unfold three D
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro V hv
  by_cases i : (V∩J).Nonempty <;> by_cases j : (V∩K).Nonempty <;> simp [i,j]

theorem lock (hi : N≤338) (hm : 0<m) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hj : Cover3 N F J d)
    (cost : ∀ k, 1≤k → k<J.card → combined N m J.card m k+d<three F) : Locked F m J := by
  intro V hv small hit
  by_contra no
  have lt := Finset.card_lt_card (show J∩V ⊂ J from
    ⟨Finset.inter_subset_left,fun h => no (h.trans Finset.inter_subset_right)⟩)
  have p := unionCost hi hm law cut hj (exact3 law hv (hit.mono Finset.inter_subset_right))
    le_rfl small ((Finset.card_le_card hj.inside).trans_eq (ground_card _))
  exact not_le_of_gt (cost _ (Finset.card_pos.mpr hit) lt) p

/-- Price the two differences at their own sizes. Keep the original
single-pair surcharge on the two cores used by the cluster bound. -/
def ceiling (n m : ℕ) :=
  max ((Finset.Ico 3 (m-1)).sup fun j => (Finset.Ico 1 j).sup fun k =>
    combined n m j m k+cost n (m-j) (m-j))
    ((Finset.Ico 1 (m-2)).sup fun k =>
      combined n m (m-1) (m-1) k+rows (GradeOmit.adjusted n m) 1 1+rows (GradeOmit.adjusted n m) 1 1)

theorem dichotomy (hi : N≤338)
    (low : 5≤m)
    (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (sub : A⊆CrookedMembers F) (size : ∀ V∈A,V.card=m) :
    three F≤ceiling N m ∨ A.card≤smallLayer m N := by
  have sparse := cut.sparse
  by_cases small : three F≤ceiling N m
  · exact .inl small
  right
  have rate := GradeOmit.tariff (m:=m) (show N≤720 by omega)
  have sep : Close N m F (GradeOmit.adjusted N m) := by
    intro J K a b h
    by_contra! short
    have z := unionCost hi (by omega) law cut (of5 a.2.2) (of5 b.2.2) a.1.le b.1.le (by omega)
    have p := Finset.card_pos.mpr h
    apply small
    refine le_trans z ((Finset.le_sup (f:=fun k =>
      combined N m (m-1) (m-1) k+rows (GradeOmit.adjusted N m) 1 1+rows (GradeOmit.adjusted N m) 1 1)
      (Finset.mem_Ico.mpr ⟨p,by omega⟩)).trans (le_max_right ..))
  have rare := clusters_at rate law (by omega) (by omega) sub size sep
  let B := A.filter fun S => ¬Repeated A m S
  have i : B⊆A := Finset.filter_subset _ _
  have inc : A⊆F := sub.trans (Finset.filter_subset _ _)
  have price : B.card≤ordinaryCap N m := by
    apply petals law cut (i.trans inc) (fun _ h => size _ (i h)) (by omega)
    intro S hs U hu ne big
    have a := size S (i hs)
    have b := size U (i hu)
    have lt := proper law (sub (i hs)) (sub (i hu)) ne
    have sm : (S∩U).card≤m-2 := by
      by_contra! no
      exact (Finset.mem_filter.mp hs).2 ⟨U,i hu,by omega⟩
    have cov : Cover3 N F (S∩U) (cost N (m-(S∩U).card) (m-(S∩U).card)) :=
      separate hi law (inc (i hs)) (inc (i hu)) (Finset.card_pos.mp (by omega))
        (Finset.card_pos.mp (by omega)) (by omega) (by omega) (by omega)
    apply lock hi (by omega) law cut cov
    intro k pos h
    apply lt_of_le_of_lt _ (lt_of_not_ge small)
    unfold ceiling
    exact le_trans (Finset.le_sup_of_le (Finset.mem_Ico.mpr ⟨big,by omega⟩)
      (Finset.le_sup (f:=fun k => combined N m (S∩U).card m k+
        cost N (m-(S∩U).card) (m-(S∩U).card)) (Finset.mem_Ico.mpr ⟨pos,h⟩))) (le_max_left ..)
  have part : (A.filter (Repeated A m)).card+B.card=A.card := Finset.card_filter_add_card_filter_not _
  unfold smallLayer
  omega

end JSP233.GradeTern

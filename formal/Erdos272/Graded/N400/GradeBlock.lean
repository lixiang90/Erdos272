module

public import Erdos272.Graded.N400.GradePivot
public import Erdos272.Graded.N400.GradeOverlap

@[expose] public section
namespace JSP233.GradeBlock
open StarCompletion GradeWindow GradeMass GradePacking
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable {N m s d : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {P Q T J K : Finset ℤ}

/-- A set meeting all but a subfamily of bounded mass. -/
structure Cover (N : ℕ) (F : Finset (Finset ℤ)) (J : Finset ℤ) (d : ℕ) : Prop where
  inside : J⊆Ground N
  cost : mass (F.filter fun V => ¬(V∩J).Nonempty)≤d

theorem exact_cover (law : Legal (Ground N) F) (hp : P∈F) (pos : P.Nonempty) :
    Cover N F P 0 := by
  refine ⟨law.1 _ hp,?_⟩
  have empty : (F.filter fun V => ¬(V∩P).Nonempty)=∅ := by
    ext V
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun h => h.2 (meets_of_mem law hp pos V h.1)
  rw [empty]; simp [mass]

/-- Members missing the intersection must hit both differences. -/
theorem shared_at {e : ℕ} (a : Price N m e) (cap : d≤m) (law : Legal (Ground N) F) (hp : P∈F) (hq : Q∈F)
    (np : P.Nonempty) (nq : Q.Nonempty) (pd : P.card≤(P∩Q).card+d)
    (qd : Q.card≤(P∩Q).card+d) (dn : d≤N) : Cover N F (P∩Q) (rows e d d) := by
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
  apply Nat.le_sub_of_add_le
  apply a.table cap law (Finset.filter_subset _ _)
    (show X⊆Ground N from Finset.sdiff_subset.trans (law.1 _ hp))
    (hit _ (meets_of_mem law hp np)) small dn
  intro x hx
  refine ⟨Y,Finset.sdiff_subset.trans (law.1 _ hq),?_,other,hit _ (meets_of_mem law hq nq)⟩
  exact fun hy => (Finset.mem_sdiff.mp hx).2
    (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩)

theorem shared (hi : N≤720) (law : Legal (Ground N) F) (hp : P∈F) (hq : Q∈F)
    (np : P.Nonempty) (nq : Q.Nonempty) (pd : P.card≤(P∩Q).card+d)
    (qd : Q.card≤(P∩Q).card+d) (dn : d≤N) : Cover N F (P∩Q) (rows N d d) :=
  shared_at (Price.usual hi) le_rfl law hp hq np nq pd qd dn

theorem combine_at {a b p q k e : ℕ} (r : Price N k e) (mk : m≤k) (cap : q≤k)
    (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (hj : Cover N F J a) (hk : Cover N F K b)
    (pj : J.card≤p) (qk : K.card≤q) (pn : p≤N) :
    mass F≤joint e m p q (J∩K).card+a+b := by
  let D := F.filter fun V => (V∩J).Nonempty ∧ (V∩K).Nonempty
  have sub : D⊆F := Finset.filter_subset _ _
  have leg : Legal (Ground N) D :=
    ⟨fun S h => law.1 S (sub h),fun S h V v => law.2 S (sub h) V (sub v)⟩
  have both : mass D≤joint e m p q (J∩K).card := by
    apply r.split mk cap leg hj.inside hk.inside
      (fun _ h => (Finset.mem_filter.mp h).2.1) (fun _ h => (Finset.mem_filter.mp h).2.2) pj qk pn
    intro x hx
    obtain ⟨V,hv,out,small⟩ := cut.crooked x (hj.inside (Finset.mem_inter.mp hx).1)
    have mem := (Finset.mem_filter.mp hv).1
    refine ⟨V,law.1 V mem,out,small,?_⟩
    intro W hw
    by_cases ne : W=V
    · subst V
      rw [Finset.inter_self]
      exact (Finset.mem_filter.mp hw).2.1.mono Finset.inter_subset_left
    exact isAP_nonempty (law.2 W (sub hw) V mem ne)
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add both hj.cost) hk.cost)
  unfold mass D
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro V hv
  by_cases i : (V∩J).Nonempty <;> by_cases j : (V∩K).Nonempty <;> simp [i,j]

theorem combine {a b p q : ℕ} (hi : N≤720) (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (hj : Cover N F J a) (hk : Cover N F K b)
    (pj : J.card≤p) (qk : K.card≤q) (pn : p≤N) :
    mass F≤joint N m p q (J∩K).card+a+b :=
  combine_at (Price.usual (m:=m+q) hi) (by omega) (by omega) law cut hj hk pj qk pn

/-- A whole class for the relation of occurring in the same short members. -/
def Locked (F : Finset (Finset ℤ)) (m : ℕ) (J : Finset ℤ) :=
  ∀ V∈F,V.card≤m → (J∩V).Nonempty → J⊆V

theorem locked_at {e : ℕ} (r : Price N m e) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hj : Cover N F J d)
    (cost : ∀ k, 1≤k → k<J.card → joint e m J.card m k+d<mass F) : Locked F m J := by
  intro V hv small hit
  by_contra no
  have lt := Finset.card_lt_card (show J∩V ⊂ J from
    ⟨Finset.inter_subset_left,fun h => no (h.trans Finset.inter_subset_right)⟩)
  have p := combine_at r le_rfl le_rfl law cut hj (exact_cover law hv (hit.mono Finset.inter_subset_right))
    le_rfl small ((Finset.card_le_card hj.inside).trans_eq (ground_card _))
  exact not_le_of_gt (cost _ (Finset.card_pos.mpr hit) lt) p

theorem locked (hi : N≤720) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hj : Cover N F J d)
    (cost : ∀ k, 1≤k → k<J.card → joint N m J.card m k+d<mass F) : Locked F m J :=
  locked_at (Price.usual hi) law cut hj cost

end JSP233.GradeBlock

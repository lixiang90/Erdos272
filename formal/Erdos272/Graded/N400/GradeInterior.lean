module

public import Erdos272.Counting.N4500.PrimitiveBoundary

@[expose] public section
namespace JSP233.GradeInterior
open StarCompletion StarResources30 LongTerminal35 PrimitiveReturn
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000

/-- Each missing spoke in the common interval can be added back to the
rooted subfamily before applying the boundary inequality. -/
private theorem restore {N c L R : ℕ} {H : Finset (Finset ℤ)} {I : Finset (ℕ×ℕ)}
    (hc : 1≤c) (cl : c<L) (lr : L≤R) (rn : R≤N)
    (hv : ValidIntervals N c L R I) (ne : I.Nonempty)
    (law : Legal (Ground N) (H∪Intervals I)) (root : Rooted H c)
    (X : Finset ℤ) (sub : X⊆Finset.Icc (L:ℤ) R) (out : ∀ x∈X, {(c:ℤ),x}∉H) :
    (APSmall H).card+(Boundary c N I).card+X.card≤(hull I).card+3 := by
  let Y := PairStar X c
  have data (S) (hs : S∈Y) : (c:ℤ)∈S ∧ S⊆Ground N ∧ IsAP S ∧ S.card≤2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    have a := Finset.mem_Icc.mp (sub hx)
    exact ⟨by simp,Finset.insert_subset ((mem_ground _ _).mpr (by omega))
      (Finset.singleton_subset_iff.mpr ((mem_ground _ _).mpr (by omega))),
      pair_isAP _ _,by simpa using Finset.card_insert_le (c:ℤ) {x}⟩
  have cross (S) (hs : S∈Y) (T) (ht : T∈H∪Y∪Intervals I) : IsAP (S∩T) := by
    refine nonempty_card_le_two_isAP ?_ ((Finset.card_le_card Finset.inter_subset_left).trans (data S hs).2.2.2)
    rcases Finset.mem_union.mp ht with h|h
    · exact ⟨c,Finset.mem_inter.mpr ⟨(data S hs).1,(Finset.mem_union.mp h).elim
        (root T) fun hy => (data T hy).1⟩⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    have xmin := Finset.mem_Icc.mp (sub hx)
    have rangeP := hv p hp
    exact ⟨x,Finset.mem_inter.mpr ⟨by simp,Finset.mem_Icc.mpr (by omega)⟩⟩
  have cases (S) (hs : S∈H∪Y∪Intervals I) : S∈H∪Intervals I ∨ S∈Y := by
    simp only [Finset.mem_union] at hs ⊢
    rcases hs with (a|b)|d
    · exact .inl (.inl a)
    · exact .inr b
    exact .inl (.inr d)
  have leg : Legal (Ground N) (H∪Y∪Intervals I) := by
    refine ⟨fun S hs => (cases S hs).elim (law.1 S) (fun h => (data S h).2.1),?_⟩
    intro S hs T ht neq
    rcases cases S hs with h|h
    · rcases cases T ht with g|g
      · exact law.2 S h T g neq
      rw [Finset.inter_comm]
      exact cross T g S hs
    exact cross S h T ht
  have pay := boundary N c L R (H∪Y) I hc lr hv ne leg
    (fun S hs => (Finset.mem_union.mp hs).elim (root S) fun h => (data S h).1)
  have inc : APSmall H ∪ Y ⊆ APSmall (H∪Y) := by
    intro S hs
    rcases Finset.mem_union.mp hs with h|h
    · obtain ⟨mem,prop⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ mem,prop⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ h,(data S h).2.2⟩
  have dis : Disjoint (APSmall H) Y := by
    apply Finset.disjoint_left.mpr
    intro S hs hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact out x hx (Finset.mem_filter.mp hs).1
  have a := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis,show Y.card=X.card from pairStar_card _ _] at a
  omega

/-- Either all crooked avoiders contain a common adjacent pair, or
at least half (rounded down) of the central spokes are absent. -/
theorem price {N c L R : ℕ} {H F E J : Finset (Finset ℤ)} {I : Finset (ℕ×ℕ)}
    (hc : 1≤c) (cl : c<L) (lr : L≤R) (rn : R≤N)
    (hv : ValidIntervals N c L R I) (ne : I.Nonempty)
    (law : Legal (Ground N) F) (inc : H∪Intervals I⊆F) (root : Rooted H c)
    (sub : E⊆F) (avoid : ∀ S∈E, (c:ℤ)∉S) (bad : ∀ S∈E, ¬IsAP S)
    (incl : J⊆E) (d : ℕ) (few : 2*(E.card-J.card)≤R-L+2*d)
    {u : ℤ} (key : ∀ S∈J, u∈S∩Finset.Icc (L:ℤ) R ∧ u+1∈S∩Finset.Icc (L:ℤ) R) :
    (APSmall H).card+(Boundary c N I).card+E.card≤N+3+d := by
  have leg : Legal (Ground N) (H∪Intervals I) :=
    ⟨fun S hs => law.1 S (inc hs),fun S hs T ht => law.2 S (inc hs) T (inc ht)⟩
  have iv : Intervals I⊆F := Finset.subset_union_right.trans inc
  let K := Finset.Icc (L:ℤ) R
  let X := K.filter fun x => ({(c:ℤ),x}:Finset ℤ)∉H
  by_cases enough : E.card-J.card≤X.card+d
  · have a := restore hc cl lr rn hv ne leg root X (Finset.filter_subset _ _)
      (fun _ hx => (Finset.mem_filter.mp hx).2)
    have b := outside law (incl.trans sub) (fun S hs => bad S (incl hs)) key I hv ne iv
    omega
  have pair : ∃ x∈K, x+1∈K ∧ ({(c:ℤ),x}:Finset ℤ)∈H ∧ ({(c:ℤ),x+1}:Finset ℤ)∈H := by
    by_contra none
    have cover : Finset.Ico (L:ℤ) R ⊆ X ∪ X.image (fun x => x-1) := by
      intro x hx
      have := Finset.mem_Ico.mp hx
      have l : x∈K := Finset.mem_Icc.mpr (by omega)
      have r : x+1∈K := Finset.mem_Icc.mpr (by omega)
      by_cases h : ({(c:ℤ),x}:Finset ℤ)∈H
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x+1,
          Finset.mem_filter.mpr ⟨r,fun g => none ⟨x,l,r,h,g⟩⟩,by omega⟩)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨l,h⟩)
    have a := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have b : (X.image (fun x => x-1)).card≤X.card := Finset.card_image_le
    rw [Int.card_Ico] at a
    omega
  obtain ⟨x,hx,hy,p,q⟩ := pair
  have hit (S) (hs : S∈E) (y : ℤ) (h : ({(c:ℤ),y}:Finset ℤ)∈H) : y∈S := by
    have miss := avoid S hs
    have neq : S≠{(c:ℤ),y} := by intro e; apply miss; rw [e]; simp
    obtain ⟨z,hz⟩ := isAP_nonempty (law.2 S (sub hs) _ (inc (Finset.mem_union_left _ h)) neq)
    obtain ⟨inS,m⟩ := Finset.mem_inter.mp hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · contradiction
    exact inS
  have a := outside (u:=x) law sub bad (fun S hs =>
    ⟨Finset.mem_inter.mpr ⟨hit S hs _ p,hx⟩,Finset.mem_inter.mpr ⟨hit S hs _ q,hy⟩⟩) I hv ne iv
  have b := boundary N c L R H I hc lr hv ne leg root
  omega

end JSP233.GradeInterior

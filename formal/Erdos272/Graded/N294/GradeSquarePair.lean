module

public import Erdos272.Graded.N310.GradeFourthNet

@[expose] public section
namespace JSP233.GradeSquare
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open GradeCorner (Clamped endpoints)
open SourceBridge208 FarCapacity112 FirstSparseCut20258
open GradeFour (four hitPrice)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n t m r : ℕ} {F A : Finset (Finset ℤ)} {c x y : ℤ} {I J S : Finset ℤ}

private theorem pinned (ap : IsAP I) (inc : I⊆S) (ord : x<y)
    (hits : Clamped 1 (x,y) S) (u : x∈I) (v : y∈I) :
    APAt (y-x) x I := by
  obtain ⟨d,p,h,_⟩ := (isAP_iff_exists_APAt _).mp ap
  have pos := h.1
  have big := Int.le_of_dvd (sub_pos.mpr ord) (apAt_dvd_sub h u v)
  have eq : d=y-x := by
    by_contra no
    have atD : x+d∈I := apAt_fill h u v (by omega) (by omega) (by simp)
    exact hits.2.2 (x+d) (inc atD) (by dsimp;omega) (by dsimp;omega) (by simp)
  rw [←eq]
  exact apAt_rebase h u

/-- Two consecutive hits fix the step in every intersection containing them.
All shared sites and the parts in the two long intervals fit on a single AP. -/
theorem intervalPair (law : Legal (Ground n) F)
    (i : I∈StepAP F 1) (j : J∈StepAP F 1) (through : c∈I∩J)
    (xi : x∈I∩J) (yi : y∈I∩J) (l : x<c) (h : c<y)
    (inc : A⊆F) (adj : ∀ S∈A,Clamped 1 (x,y) S) :
    four A+(I∪J).card≤n := by
  let E := fun S => (Ground n).filter fun z => ∃ T∈F,S≠T ∧ x∈T ∧ y∈T ∧ z∈T
  have outside (S) (hs : S∈A) : c∉S :=
    fun ch => (adj S hs).2.2 c ch l h (by simp)
  have take (S) (hs : S∈A) : I∪J⊆E S := by
    intro z hz
    rcases Finset.mem_union.mp hz with u|u
    · exact Finset.mem_filter.mpr ⟨law.1 I (subset F 1 i) u,I,subset F 1 i,
        fun e => outside S hs (e.symm ▸ (Finset.mem_inter.mp through).1),
        (Finset.mem_inter.mp xi).1,(Finset.mem_inter.mp yi).1,u⟩
    · exact Finset.mem_filter.mpr ⟨law.1 J (subset F 1 j) u,J,subset F 1 j,
        fun e => outside S hs (e.symm ▸ (Finset.mem_inter.mp through).2),
        (Finset.mem_inter.mp xi).2,(Finset.mem_inter.mp yi).2,u⟩
  have price (S) (hs : S∈A) : min 4 (Defect S)≤(S\E S).card := by
    have xs : x∈S := (adj S hs).1
    have ys : y∈S := (adj S hs).2.1
    have left : x∈S∩E S := Finset.mem_inter.mpr ⟨xs,take S hs (Finset.mem_union_left _
      (Finset.mem_inter.mp xi).1)⟩
    have piece (z) (hz : z∈S∩E S) :
        ∃ T⊆S∩E S,x∈T ∧ z∈T ∧ APAt (y-x) x T := by
      obtain ⟨u,w⟩ := Finset.mem_inter.mp hz
      obtain ⟨_,T,mem,ne,a,b,v⟩ := Finset.mem_filter.mp w
      have zt := Finset.mem_inter.mpr ⟨u,v⟩
      have xt := Finset.mem_inter.mpr ⟨xs,a⟩
      have yt := Finset.mem_inter.mpr ⟨ys,b⟩
      refine ⟨S∩T,?_,xt,zt,pinned (law.2 S (inc hs) T mem ne)
        Finset.inter_subset_left (l.trans h) (adj S hs) xt yt⟩
      intro w hw
      obtain ⟨ws,wt⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_inter.mpr ⟨ws,Finset.mem_filter.mpr
        ⟨law.1 T mem wt,T,mem,ne,a,b,wt⟩⟩
    obtain ⟨L,li,lx,lo,pl⟩ := piece _ (low_spec ⟨_,left⟩).1
    obtain ⟨R,ri,rx,ro,pr⟩ := piece _ (high_spec ⟨_,left⟩).1
    have ap : APAt (y-x) x (L∪R) := by
      change PrivateUnion.APAt (y-x) x (fun u => u∈L∪R)
      simpa only [Finset.mem_union] using PrivateUnion.union_APAt (y-x) x
        (fun u => u∈L) (fun u => u∈R) pl pr lx rx
    have lo' := Finset.mem_union_left R lo
    have eq : S∩E S=L∪R := by
      refine Finset.Subset.antisymm ?_ (Finset.union_subset li ri)
      intro z hz
      obtain ⟨T,_,xt,zt,q⟩ := piece z hz
      have dv := apAt_dvd_sub ap (Finset.mem_union_left R lx) lo'
      apply apAt_fill ap lo' (Finset.mem_union_right L ro)
        ((low_spec ⟨_,left⟩).2 _ hz) ((high_spec ⟨_,left⟩).2 _ hz)
      rw [show z-Low (S∩E S)=z-x-(Low (S∩E S)-x) by omega]
      exact dvd_sub (apAt_dvd_sub q xt zt) dv
    have good : IsAP (S∩E S) := by
      rw [eq]
      exact (isAP_iff_exists_APAt _).mpr ⟨_,_,ap,Finset.mem_union_left R lx⟩
    have bound := AP_card_le_max good Finset.inter_subset_left
    have := Finset.card_sdiff_add_card_inter S (E S)
    unfold Defect
    omega
  have disj : Set.Pairwise (↑A) (fun S T => Disjoint (S\E S) (T\E T)) := by
    intro S hs T ht ne
    apply Finset.disjoint_left.mpr
    intro z su tu
    have v := (Finset.mem_sdiff.mp tu).1
    exact (Finset.mem_sdiff.mp su).2 (Finset.mem_filter.mpr
      ⟨law.1 T (inc ht) v,T,inc ht,ne,(adj T ht).1,(adj T ht).2.1,v⟩)
  have sub : A.biUnion (fun S => S\E S)⊆Ground n\(I∪J) := by
    intro z hz
    obtain ⟨S,hs,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨zs,ze⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨law.1 S (inc hs) zs,fun u => ze (take S hs u)⟩
  have sum := Finset.sum_le_sum price
  rw [←Finset.card_biUnion disj] at sum
  exact (Nat.add_le_add_right (sum.trans (Finset.card_le_card sub)) _).trans_eq
    ((Finset.card_sdiff_add_card_eq_card (Finset.union_subset
      (law.1 _ (subset F 1 i)) (law.1 _ (subset F 1 j)))).trans (ground_card n))

end JSP233.GradeSquare

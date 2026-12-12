module

public import Erdos272.Counting.N3400.CoverSites

@[expose] public section
namespace JSP233.SplitWindow
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open APClasses88404 APClassFrame88404 CoverWindow
noncomputable section
open scoped Classical BigOperators
set_option autoImplicit false

variable {n a k d : ℕ} {F : Finset (Finset ℤ)} {I S P : Finset ℤ} {x t : ℤ}

/-- If an interval through a mark meets the core twice, then its intersection
with the member has strictly smaller step. -/
private theorem finer (law : Legal (Ground n) F) (hs : S∈F) (hi : I∈StepAP F 1)
    (core : MaximumAPCore S P) (ap : APAt (d:ℤ) t P)
    (mark : x∈S\P) (hit : x∈I) (two : 2≤(P∩I).card) :
    ∃ e : ℤ, e<d ∧ APAt e x (S∩I) := by
  have ne : S≠I := by
    intro eq
    have apS : IsAP S := by
      rw [eq,segment hi]
      rw [segment hi] at hit
      exact UnitPrivate32.icc_isAP _ _ (by have := Finset.mem_Icc.mp hit;omega)
    have := core.2.2 S (Finset.Subset.refl _) apS
    have := Finset.card_sdiff_add_card_eq_card core.1
    have := Finset.card_pos.mpr ⟨x,mark⟩
    omega
  have step : APAt (d:ℤ) t (P∩I) := by
    obtain ⟨pos,u,v,h⟩ := ap
    rw [segment hi]
    refine ⟨pos,max u (Low I),min v (High I),fun z => ?_⟩
    simp only [Finset.mem_inter,Finset.mem_Icc,h,max_le_iff,le_min_iff]
    tauto
  have inc : P∩I⊆S∩I := Finset.inter_subset_inter core.1 (Finset.Subset.refl _)
  obtain ⟨u,_,hu,hv,_⟩ := apAt_adjacent_min step two
  obtain ⟨e,p,h,_⟩ := (isAP_iff_exists_APAt _).mp (law.2 S hs I (subset F 1 hi) ne)
  have le : e≤d := Int.le_of_dvd ap.1 (by
    simpa only [add_sub_cancel_left] using apAt_dvd_sub h (inc hu) (inc hv))
  have hx := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp mark).1,hit⟩
  refine ⟨e,lt_of_le_of_ne le ?_,apAt_rebase h hx⟩
  intro eq
  have ha : APAt (d:ℤ) u (S∩I) := eq ▸ apAt_rebase h (inc hu)
  have pu := (Finset.mem_inter.mp hu).1
  have union : APAt (d:ℤ) u (P∪(S∩I)) := by
    simpa only [APAt,Finset.mem_union] using
      PrivateUnion.union_APAt (d:ℤ) u (fun y => y∈P) (fun y => y∈S∩I)
        (apAt_rebase ap pu) ha pu (inc hu)
  have same := (maximum_core_is_maximal core).2.2 _ Finset.subset_union_left
    (Finset.union_subset core.1 Finset.inter_subset_left)
    ((isAP_iff_exists_APAt _).mpr ⟨_,u,union,Finset.mem_union_left _ pu⟩)
  exact (Finset.mem_sdiff.mp mark).2 (same ▸ Finset.mem_union_right P hx)

/-- The injection moves each site one step towards the mark. All images lie
outside the core, and stay on the chosen side of the mark. -/
private theorem side (law : Legal (Ground n) F) (hs : S∈F) (hi : I∈StepAP F 1)
    (core : MaximumAPCore S P) (ap : APAt (d:ℤ) t P)
    (mark : x∈S\P) (hit : x∈I) (A : Finset ℤ) (inc : A⊆P∩I)
    (left : Bool) (dir : ∀ z∈A,if left then z<x else x<z) :
    A.card≤((S\P).filter fun z => if left then z≤x else x≤z).card := by
  by_cases small : A.card≤1
  · apply small.trans
    exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨mark,by simp⟩⟩
  obtain ⟨e,sm,h⟩ := finer law hs hi core ap mark hit (by have := Finset.card_le_card inc;omega)
  have ep := h.1
  have hx := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp mark).1,hit⟩
  apply Finset.card_le_card_of_injOn (fun z => if left then z+e else z-e)
  · intro z hz
    obtain ⟨zp,zi⟩ := Finset.mem_inter.mp (inc hz)
    have zr := Finset.mem_inter.mpr ⟨core.1 zp,zi⟩
    have lt := dir z hz
    have nodiv : ¬(d:ℤ)∣e := fun dv => (not_le_of_gt sm) (Int.le_of_dvd ep dv)
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_sdiff]
    cases left
    · simp at lt ⊢
      have dv := apAt_dvd_sub h hx zr
      have b := Int.le_of_dvd (sub_pos.mpr lt) dv
      have diff : e ∣ z-e-x := by rw [show z-e-x=z-x-e by ring];exact dvd_sub dv (dvd_refl e)
      exact ⟨⟨(Finset.mem_inter.mp (apAt_fill h hx zr (by omega) (by omega) diff)).1,
        fun m => nodiv (by simpa using apAt_dvd_sub ap m zp)⟩, by omega⟩
    · simp at lt ⊢
      have b := Int.le_of_dvd (sub_pos.mpr lt) (apAt_dvd_sub h zr hx)
      have diff : e ∣ z+e-z := by simp
      exact ⟨⟨(Finset.mem_inter.mp (apAt_fill h zr hx (by omega) (by omega) diff)).1,
        fun m => nodiv (by simpa using apAt_dvd_sub ap zp m)⟩, by omega⟩
  · intro u _ v _ eq
    cases left <;> simp at eq <;> omega

/-- The central mark is the only one that can be counted on both sides. -/
theorem missed (law : Legal (Ground n) F) (hs : S∈F)
    (core : MaximumAPCore S P) (ap : APAt (d:ℤ) t P)
    (large : a+1≤P.card) (few : (S\P).card≤k) (mark : x∈S\P) :
    a≤(P\zone F x).card+k := by
  have sz := Finset.card_sdiff_add_card_inter P (zone F x)
  rcases (cover F x).eq_empty_or_nonempty with e|ne
  · have up : (P∩zone F x).card≤1 := by
      apply (Finset.card_le_card Finset.inter_subset_right).trans
      simp [zone,e]
    omega
  obtain ⟨I,i,J,j,ix,jx,_,seg⟩ := extremes ne
  let A := P∩zone F x
  have total := Finset.card_filter_add_card_filter_not (s:=A) (fun z => z<x)
  have L := side law hs i core ap mark ix (A.filter fun z => z<x) (by
    intro z hz
    obtain ⟨h,lt⟩ := Finset.mem_filter.mp hz
    obtain ⟨p,zx⟩ := Finset.mem_inter.mp h
    rw [zone_full ne,seg] at zx
    refine Finset.mem_inter.mpr ⟨p,?_⟩
    rw [segment i]
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp zx).1,lt.le.trans ((high_spec ⟨x,ix⟩).2 x ix)⟩)
    true (fun _ h => (Finset.mem_filter.mp h).2)
  have gt (z : ℤ) (h : z∈A.filter fun z => ¬z<x) : x<z := by
    obtain ⟨q,u⟩ := Finset.mem_filter.mp h
    have diff : z≠x := fun eq => (Finset.mem_sdiff.mp mark).2 (eq ▸ (Finset.mem_inter.mp q).1)
    omega
  have R := side law hs j core ap mark jx (A.filter fun z => ¬z<x) (by
    intro z hz
    obtain ⟨p,zx⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp hz).1
    rw [zone_full ne,seg] at zx
    refine Finset.mem_inter.mpr ⟨p,?_⟩
    rw [segment j]
    exact Finset.mem_Icc.mpr ⟨((low_spec ⟨x,jx⟩).2 x jx).trans (gt z hz).le,(Finset.mem_Icc.mp zx).2⟩)
    false gt
  let B := (S\P).filter fun z => z≤x
  let C := (S\P).filter fun z => x≤z
  have one : (B∩C).card≤1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    simp only [B,C,Finset.mem_inter,Finset.mem_filter] at hu hv
    omega
  have sum := Finset.card_union_add_card_inter B C
  have upper : (B∪C).card≤k :=
    (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans few
  change _≤B.card at L
  change _≤C.card at R
  change _+A.card=_ at sz
  omega

#print axioms missed
end
end JSP233.SplitWindow

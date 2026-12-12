module

public import Erdos272.Counting.N4500.PrimitiveReturn

@[expose] public section
namespace JSP233.PrimitiveReturn
open StarCompletion PrivatePairExistence StarResources30 StepHall33 CoreAP34 LongTerminal35
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- A boundary code is either in the union or one unit beyond an
extreme endpoint. The full interval uses the root itself. -/
private theorem cover {N c L R : ℕ} {I : Finset (ℕ×ℕ)} (hLR : L≤R)
    (hv : ValidIntervals N c L R I) (hne : (hull I).Nonempty)
    {p} (hp : p∈Boundary c N I) :
    (BoundaryCode c N p:ℤ)∈insert (c:ℤ) (insert ((hull I).min' hne-1)
      (insert ((hull I).max' hne+1) (hull I))) := by
  obtain ⟨mem,edge⟩ := Finset.mem_filter.mp hp
  obtain ⟨ca,al,rb,bn⟩ := hv p mem
  have left : (p.1:ℤ)∈hull I :=
    Finset.mem_biUnion.mpr ⟨p,mem,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have right : (p.2:ℤ)∈hull I :=
    Finset.mem_biUnion.mpr ⟨p,mem,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  have ml := Finset.min'_le _ _ left
  have mr := Finset.le_max' _ _ right
  simp only [BoundaryCode,Finset.mem_insert]
  split
  · split
    · exact .inl rfl
    · by_cases endp : (p.2:ℤ)=(hull I).max' hne
      · exact .inr (.inr (.inl (by omega)))
      obtain ⟨q,hq,hit⟩ := Finset.mem_biUnion.mp (show (hull I).max' hne∈I.biUnion Interval from Finset.max'_mem _ _)
      have z := Finset.mem_Icc.mp hit
      obtain ⟨_,ql,_,_⟩ := hv q hq
      exact .inr (.inr (.inr (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩)))
  · by_cases endp : (p.1:ℤ)=(hull I).min' hne
    · exact .inr (.inl (by omega))
    obtain ⟨q,hq,hit⟩ := Finset.mem_biUnion.mp (show (hull I).min' hne∈I.biUnion Interval from Finset.min'_mem _ _)
    have z := Finset.mem_Icc.mp hit
    obtain ⟨_,_,rq,_⟩ := hv q hq
    exact .inr (.inr (.inr (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩)))

theorem boundary (N c L R : ℕ) (H : Finset (Finset ℤ))
    (I : Finset (ℕ×ℕ)) (_hc : 1≤c) (hLR : L≤R)
    (hv : ValidIntervals N c L R I) (hne : I.Nonempty)
    (hlegal : Legal (Ground N) (H∪Intervals I)) (hroot : Rooted H (c:ℤ)) :
    (APSmall H).card+(Boundary c N I).card≤(hull I).card+3 := by
  have hH : Legal (Ground N) H := ⟨fun S hS => hlegal.1 S (Finset.mem_union_left _ hS),
    fun S hS T hT he => hlegal.2 S (Finset.mem_union_left _ hS) T (Finset.mem_union_left _ hT) he⟩
  let K := CenterPool c N I
  let C := (Boundary c N I).image (fun p => (BoundaryCode c N p:ℤ))
  have hsmall : APSmall H⊆PairStar K (c:ℤ) := by
    intro S hS
    obtain ⟨x,hxG,hSx⟩ := Finset.mem_image.mp (apSmall_subset_pairStar (c:ℤ) (Ground N) H hH hroot hS)
    have hSF := (Finset.mem_filter.mp hS).1
    have hxI : ∀ p∈I, x∈Interval p := by
      intro p hp
      obtain ⟨hcp,_,_,_⟩ := hv p hp
      have hcnot : (c:ℤ)∉Interval p := by simp only [Interval,Finset.mem_Icc]; omega
      have hneS : S≠Interval p := by intro he; exact hcnot (he ▸ hroot S hSF)
      obtain ⟨y,hy⟩ := isAP_nonempty (hlegal.2 S (Finset.mem_union_left _ hSF) (Interval p)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)) hneS)
      obtain ⟨hyS,hyp⟩ := Finset.mem_inter.mp hy
      rw [←hSx] at hyS
      simp only [Finset.mem_insert,Finset.mem_singleton] at hyS
      rcases hyS with rfl|rfl
      · exact False.elim (hcnot hyp)
      · exact hyp
    have hxK : x∈K := by
      obtain ⟨p,hp⟩ := hne
      obtain ⟨hcp,_,_,_⟩ := hv p hp
      have hxp := Finset.mem_Icc.mp (hxI p hp)
      have hxN := (mem_ground N x).mp hxG
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hxN.2⟩,hxI⟩
    exact Finset.mem_image.mpr ⟨x,hxK,hSx⟩
  have hsc := (Finset.card_le_card hsmall).trans_eq (pairStar_card K (c:ℤ))
  have hbc : C.card=(Boundary c N I).card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    have hcode : BoundaryCode c N p=BoundaryCode c N q := by
      change (BoundaryCode c N p:ℤ)=(BoundaryCode c N q:ℤ) at he
      exact_mod_cast he
    exact boundary_code_injective N c L R I hLR hv (legal_interval_meet N c L R H I hLR hv hlegal) hp hq hcode
  have hdis : Disjoint K C := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxC
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hxC
    exact (boundary_code_bounds N c L R I hLR hv hp).2.2
      ((Finset.mem_filter.mp hxK).2 p (Finset.mem_filter.mp hp).1)
  obtain ⟨p,hp⟩ := hne
  have ne : (hull I).Nonempty := by
    obtain ⟨_,l,r,_⟩ := hv p hp
    exact ⟨(L:ℤ),Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩⟩
  let A := insert ((hull I).max' ne+1) (hull I)
  let D := insert ((hull I).min' ne-1) A
  have sub : K∪C⊆insert (c:ℤ) D := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨p,hp,(Finset.mem_filter.mp h).2 p hp⟩)))
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    exact cover hLR hv ne hq
  have a : A.card≤(hull I).card+1 := Finset.card_insert_le _ _
  have b : D.card≤A.card+1 := Finset.card_insert_le _ _
  have t := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_union_of_disjoint hdis,hbc] at t
  omega

#print axioms boundary
end
end JSP233.PrimitiveReturn

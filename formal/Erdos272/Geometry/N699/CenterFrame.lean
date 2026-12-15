module

public import Erdos272.Geometry.N699.CenterFill

@[expose] public section
namespace JSP233.CenterFill
open StarCompletion APShadowCapacity16858 UnitShadowGeometry291012
open APClassFrame88404 AffineLine30 AffineShadow94488
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Short intervals inside a single member use only triples already in the
shadow. The enlarged family is used solely for interval geometry. -/
theorem frame {N d w k s : ℕ} {U : Finset (Finset ℤ)}
    (f : Frame N d U) (hd : 0<d) (span : f.size-1≤w)
    (long : ∀ S∈U,k<S.card) (allowed : s=0 ∨ (1≤k ∧ s=slots k)) :
    ∃ y : ℝ, 0≤y ∧ 2*y≤w ∧ 8*y^3≤6*((APShadow U).card:ℝ)+w ∧
      ((U.card:ℝ)+s≤w+y^2 ∨ ((U.card:ℝ)≤w+y^2 ∧ U.card≤k*w ∧ s=slots k)) := by
  have hspan : (f.size:ℝ)-1≤w := by
    have a : ((f.size-1:ℕ):ℝ)≤w := by exact_mod_cast span
    simpa only [Nat.cast_sub f.size_positive,Nat.cast_one] using a
  have plain := geometry f hd
  rcases allowed with rfl|⟨pos,rfl⟩
  · obtain ⟨y,a,b,c,e⟩ := plain
    exact ⟨y,a,by linarith only [b,hspan],by linarith only [e,hspan],.inl (by push_cast;linarith only [c,hspan])⟩
  have hdZ : (0:ℤ)<d := by exact_mod_cast hd
  have size : f.family.card=U.card := by
    have h := mapFamily_card f.offset (d:ℤ) hdZ f.family
    rw [f.mapped] at h
    exact h.symm
  by_cases cover : ∃ S∈f.family, Finset.Icc (f.root-k) (f.root+k)⊆S
  swap
  · have thin := strips f.root_ground f.ground f.common_root f.intervals f.card_two pos cover
    obtain ⟨y,a,b,c,e⟩ := plain
    rw [size] at thin
    exact ⟨y,a,by linarith only [b,hspan],by linarith only [e,hspan],
      .inr ⟨by linarith only [c,hspan],thin.trans (Nat.mul_le_mul_left k span),rfl⟩⟩
  obtain ⟨P,hp,sub⟩ := cover
  obtain ⟨D,num,info⟩ := triangle f.root pos
  let V := f.family∪D
  have dis : Disjoint f.family D := by
    refine Finset.disjoint_left.mpr ?_
    intro S hs hx
    have mem : mapSet f.offset (d:ℤ) S∈U := by
      apply Finset.subset_of_eq f.mapped
      exact Finset.mem_image.mpr ⟨S,hs,rfl⟩
    have gt := long _ mem
    rw [mapSet_card _ _ hdZ] at gt
    exact (not_lt_of_ge (info _ hx).2.2.1) gt
  have points : V.card=U.card+slots k := by
    rw [Finset.card_union_of_disjoint dis,size,slots]; omega
  have shadow : (APShadow V).card≤(APShadow U).card := by
    have eq := map_shadow_card f.offset (d:ℤ) hdZ f.family
    rw [f.mapped] at eq
    rw [eq]
    apply Finset.card_le_card
    intro X hx
    obtain ⟨S,hs,hx⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp hs with h|h
    · exact Finset.mem_biUnion.mpr ⟨S,h,hx⟩
    obtain ⟨inc,len⟩ := Finset.mem_powersetCard.mp hx
    exact Finset.mem_biUnion.mpr ⟨P,hp,Finset.mem_powersetCard.mpr
      ⟨inc.trans ((info S h).2.2.2.1.trans sub),len⟩⟩
  have ground (S) (hs : S∈V) : S⊆Ground f.size :=
    (Finset.mem_union.mp hs).elim (f.ground S)
      (fun h => (info S h).2.2.2.1.trans (sub.trans (f.ground P hp)))
  obtain ⟨y,hy,sq,card,mass⟩ := interval_geometry f.root_ground ground
    (fun S hs => (Finset.mem_union.mp hs).elim (f.common_root S) (fun h => (info S h).1))
    (fun S hs => (Finset.mem_union.mp hs).elim (f.intervals S) (fun h => (info S h).2.2.2.2))
    (fun S hs => (Finset.mem_union.mp hs).elim (f.card_two S) (fun h => (info S h).2.1))
  have u : ((f.size-1:ℕ):ℝ)≤w := by exact_mod_cast span
  have v : ((APShadow V).card:ℝ)≤(APShadow U).card := by exact_mod_cast shadow
  have lim : 2*y≤((f.size-1:ℕ):ℝ) := by
    by_contra! small
    have := mul_pos (sub_pos.mpr small) (show 0<2*y+((f.size-1:ℕ):ℝ) by
      linarith only [small,Nat.cast_nonneg (α:=ℝ) (f.size-1)])
    nlinarith only [this,sq]
  rw [points,Nat.cast_add] at card
  exact ⟨y,hy,lim.trans u,by linarith only [mass,u,v],.inl (by linarith only [card,u])⟩

#print axioms frame
end
end JSP233.CenterFill

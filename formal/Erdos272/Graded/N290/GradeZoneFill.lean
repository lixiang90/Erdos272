module

public import Erdos272.Graded.N294.GradeSquareCredit

@[expose] public section
namespace JSP233.GradeZone
open StarCompletion APGeometry APCount41 APClasses88404 CenterFill
open GradeSquare (Filled inner span)
open CoverWindow (zone cover)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The auxiliary family need only be legal by itself. We never impose
an intersection condition on a new interval and an old crooked set. -/
def Extension (F : Finset (Finset ℤ)) (n j : ℕ) : Prop :=
  ∃ V, Legal (Ground n) V ∧ (StepAP F 1).card+j≤(StepAP V 1).card ∧
    ∀ x,zone V x=zone F x

variable {n k j t : ℕ} {F V : Finset (Finset ℤ)} {c : ℤ} {I : Finset ℤ}

private theorem segment {a b : ℤ} (h : a≤b) : IsAP (Finset.Icc a b) := by
  refine ⟨1,a,by omega,a,b,?_,Finset.mem_Icc.mpr ⟨le_rfl,h⟩⟩
  intro x
  simp

private theorem keep (law : Legal (Ground n) F)
    (sub : StepAP F 1⊆V)
    (rows : ∀ S∈V,c∈S ∧ (∃ a b,S=Finset.Icc a b) ∧ 2≤S.card ∧ ∃ R∈StepAP F 1,S⊆R)
    (many : (StepAP F 1).card+j≤V.card) : Extension F n j := by
  have lawful : Legal (Ground n) V := by
    constructor
    · intro S hs
      obtain ⟨_,_,_,R,r,u⟩ := rows S hs
      exact u.trans (law.1 R (subset _ _ r))
    intro S hs T ht _
    obtain ⟨cs,⟨l,r,rfl⟩,_⟩ := rows S hs
    obtain ⟨ct,⟨a,b,rfl⟩,_⟩ := rows T ht
    rw [show Finset.Icc l r∩Finset.Icc a b=Finset.Icc (max l a) (min r b) by
      ext; simp only [Finset.mem_inter,Finset.mem_Icc]; omega]
    rw [Finset.mem_Icc] at cs ct
    exact segment (by omega)
  have all : V⊆StepAP V 1 := by
    intro S hs
    obtain ⟨_,⟨l,r,rfl⟩,len,_⟩ := rows S hs
    rw [Int.card_Icc] at len
    have h := segment (show l≤r by omega)
    refine Finset.mem_filter.mpr ⟨hs,h,by rw [Int.card_Icc]; exact len,?_⟩
    obtain ⟨pos,p,hp⟩ := actual_step h
    have d := apAt_dvd_sub hp (show l∈Finset.Icc l r by rw [Finset.mem_Icc];omega)
      (show l+1∈Finset.Icc l r by rw [Finset.mem_Icc];omega)
    have := Int.le_of_dvd (show 0<l+1-l by omega) d
    omega
  refine ⟨V,lawful,many.trans (Finset.card_le_card all),fun x => ?_⟩
  suffices cover V x=cover F x by rw [zone,zone,this]
  ext z
  constructor
  · intro h
    obtain ⟨S,u,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨s,g⟩ := Finset.mem_filter.mp u
    obtain ⟨_,_,_,R,r,inc⟩ := rows S (subset _ _ s)
    exact Finset.mem_biUnion.mpr ⟨R,Finset.mem_filter.mpr ⟨r,inc g⟩,inc h⟩
  intro h
  obtain ⟨S,u,h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨s,g⟩ := Finset.mem_filter.mp u
  exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_filter.mpr ⟨all (sub s),g⟩,h⟩

/-- Complete the square under one of the spanning intervals. -/
theorem complete (law : Legal (Ground n) F) (root : ∀ S∈StepAP F 1,c∈S)
    (i : I∈StepAP F 1) (coverI : span c t⊆I)
    (size : (inner F c t).card+1+j+core (n-1) k≤(t+1)^2) : Extension F n j := by
  let X := Finset.Icc (c-t) c
  let Y := Finset.Icc c (c+t)
  let D := (X ×ˢ Y).erase (c,c)
  let f := fun p : ℤ × ℤ => Finset.Icc p.1 p.2
  have coords (p) (hp : p∈D) :
      c-t≤p.1 ∧ p.1≤c ∧ c≤p.2 ∧ p.2≤c+t ∧ p.1<p.2 := by
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp hp
    obtain ⟨a,b⟩ := Finset.mem_product.mp m
    obtain ⟨u,v⟩ := Finset.mem_Icc.mp a
    obtain ⟨w,z⟩ := Finset.mem_Icc.mp b
    exact ⟨u,v,w,z,by by_contra! h; exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))⟩
  have desc (S) (hs : S∈D.image f) :
      S⊆span c t ∧ c∈S ∧ (∃ a b,S=Finset.Icc a b) ∧ 2≤S.card := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a,b,u,v,l⟩ := coords p hp
    exact ⟨Finset.Icc_subset_Icc a v,Finset.mem_Icc.mpr ⟨b,u⟩,⟨_,_,rfl⟩,by
      unfold f;rw [Int.card_Icc];omega⟩
  have num : (D.image f).card+1=(t+1)^2 := by
    have inj : Set.InjOn f (D : Set (ℤ × ℤ)) := by
      intro p hp q hq e
      have le (p q) (hp : p∈D) (e : f p=f q) : q.1≤p.1 ∧ p.2≤q.2 := by
        have l := (coords p hp).2.2.2.2.le
        have a : p.1∈f p := Finset.mem_Icc.mpr ⟨le_rfl,l⟩
        have b : p.2∈f p := Finset.mem_Icc.mpr ⟨l,le_rfl⟩
        rw [e] at a b
        exact ⟨(Finset.mem_Icc.mp a).1,(Finset.mem_Icc.mp b).2⟩
      exact Prod.ext ((le _ _ hq e.symm).1.antisymm (le _ _ hp e).1)
        ((le _ _ hp e).2.antisymm (le _ _ hq e.symm).2)
    have self : (c,c)∈X ×ˢ Y := by simp [X,Y]
    rw [Finset.card_image_of_injOn inj,Finset.card_erase_add_one self,Finset.card_product,
      show X.card=t+1 by unfold X;rw [Int.card_Icc];omega,
      show Y.card=t+1 by unfold Y;rw [Int.card_Icc];omega,pow_two]
  let U := StepAP F 1
  let V := U∪D.image f
  have cap : U.card+j+core (n-1) k≤V.card := by
    have inc : U∩D.image f⊆inner F c t := by
      intro S hs
      obtain ⟨u,d⟩ := Finset.mem_inter.mp hs
      exact Finset.mem_filter.mpr ⟨u,(desc S d).1⟩
    have small := Finset.card_le_card inc
    have := Finset.card_union_add_card_inter U (D.image f)
    unfold V
    omega
  refine keep (V:=V) (c:=c) law Finset.subset_union_left ?_ (le_trans (Nat.le_add_right ..) cap)
  intro S h
  rcases Finset.mem_union.mp h with m|m
  · exact ⟨root S m,⟨_,_,CoverWindow.segment m⟩,card_two m,S,m,Finset.Subset.refl _⟩
  obtain ⟨sub,cm,seg,long⟩ := desc S m
  exact ⟨cm,seg,long,I,i,sub.trans coverI⟩

end JSP233.GradeZone

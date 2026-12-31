module

public import Erdos272.Graded.N294.GradeSquareHoles

@[expose] public section
namespace JSP233.GradeSquare
open StarCompletion PrivatePairExistence APGeometry APShadowCapacity16858 IntrinsicTriples208
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open CenterFill GradeBlank UnitShadowGeometry291012
open Width1360Window (lower)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

open APCount41

def Filled (F : Finset (Finset ℤ)) (n k j : ℕ) : Prop :=
  j=0 ∨ ∃ y : ℝ, 0≤y ∧
    8*y^3≤6*((APShadow (StepAP F 1)).card:ℝ)+((n-1:ℕ):ℝ) ∧
    ((StepAP F 1).card:ℝ)+j+core (n-1) k≤((n-1:ℕ):ℝ)+y^2

variable {n k j t : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {I : Finset ℤ}

/-- Fill all intervals in the square for the shadow calculation only.
The singleton at the common point does not contribute. -/
theorem fill (law : Legal (Ground n) F) (root : ∀ S∈StepAP F 1,c∈S)
    (i : I∈StepAP F 1) (cover : span c t⊆I)
    (size : (inner F c t).card+1+j+core (n-1) k≤(t+1)^2) : Filled F n k j := by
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
  have shadow : APShadow V⊆APShadow U := by
    intro P hp
    obtain ⟨S,hs,g⟩ := Finset.mem_biUnion.mp hp
    rcases Finset.mem_union.mp hs with m|m
    · exact Finset.mem_biUnion.mpr ⟨S,m,g⟩
    obtain ⟨ps,h⟩ := Finset.mem_powersetCard.mp g
    exact Finset.mem_biUnion.mpr ⟨I,i,Finset.mem_powersetCard.mpr ⟨ps.trans ((desc S m).1.trans cover),h⟩⟩
  have cm := law.1 I (subset F 1 i) (root I i)
  obtain ⟨y,hy,_,card,sh⟩ := interval_geometry (U:=V) cm (fun S h =>
    (Finset.mem_union.mp h).elim (fun m => law.1 S (subset F 1 m))
      (fun m => ((desc S m).1.trans cover).trans (law.1 _ (subset F 1 i))))
    (fun S h => (Finset.mem_union.mp h).elim (root S) (fun m => (desc S m).2.1))
    (fun S h => (Finset.mem_union.mp h).elim (fun m => ⟨_,_,CoverWindow.segment m⟩)
      (fun m => (desc S m).2.2.1))
    (fun S h => (Finset.mem_union.mp h).elim (fun m => card_two m) (fun m => (desc S m).2.2.2))
  right
  refine ⟨y,hy,sh.trans (by gcongr),?_⟩
  rw [add_comm (y^2)] at card
  exact le_trans (by exact_mod_cast cap : (U.card:ℝ)+j+core (n-1) k≤(V.card:ℝ)) card

end JSP233.GradeSquare

module

public import Erdos272.Graded.N294.GradeSquareSpan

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

noncomputable def inner (F : Finset (Finset ℤ)) (c : ℤ) (t : ℕ) :=
  (StepAP F 1).filter fun S => S⊆span c t

def close (c : ℤ) (t : ℕ) (p : ℤ × ℤ) :=
  p.1∈span c t ∧ p.2∈span c t ∧ p.1<c ∧ c<p.2

/-- The common segment of the short intervals pays for all members
meeting it. The others use distinct cells indexed by consecutive hits. -/
theorem holes (law : Legal (Ground n) F) (root : ∀ S∈StepAP F 1,c∈S)
    (nonempty : (inner F c t).Nonempty) :
    ∃ K⊆Ground n, ∃ B : Finset (ℤ × ℤ), 1≤K.card ∧
      4*((inner F c t).card+B.card)≤(2*t+2+1-K.card)^2 ∧
      (∀ p∈B,close c t p) ∧
      ∀ S∈F,¬(S∩K).Nonempty → ∃ p∈B,Clamped 1 p S := by
  let A := inner F c t
  have inc : A⊆StepAP F 1 := Finset.filter_subset ..
  have neat (S) (hs : S∈A) := (Finset.mem_filter.mp hs).2
  have ne (S) (hs : S∈A) : S.Nonempty := ⟨c,root S (inc hs)⟩
  obtain ⟨U,u,ul⟩ := Finset.exists_max_image A Low nonempty
  obtain ⟨V,v,vr⟩ := Finset.exists_min_image A High nonempty
  let L := Low U
  let R := High V
  have lc : L≤c := (low_spec (ne U u)).2 _ (root U (inc u))
  have cr : c≤R := (high_spec (ne V v)).2 _ (root V (inc v))
  have lw := Finset.mem_Icc.mp (neat _ u (low_spec (ne U u)).1)
  have rw := Finset.mem_Icc.mp (neat _ v (high_spec (ne V v)).1)
  change c-t≤L ∧ L≤c+t at lw
  change c-t≤R ∧ R≤c+t at rw
  let K := Finset.Icc L R
  have sub : K⊆Ground n := by
    have l := (mem_ground n L).mp (law.1 _ (subset F 1 (inc u)) (low_spec (ne U u)).1)
    have h := (mem_ground n R).mp (law.1 _ (subset F 1 (inc v)) (high_spec (ne V v)).1)
    intro z hz
    have := Finset.mem_Icc.mp hz
    exact (mem_ground n z).mpr (by omega)
  let X := Finset.Icc (c-t) L
  let Y := Finset.Icc R (c+t)
  let D := X ×ˢ Y
  let E := A.image fun S => (Low S,High S)
  have inside : E⊆D := by
    intro p hp
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    have a := Finset.mem_Icc.mp (neat _ hs (low_spec (ne S hs)).1)
    have b := Finset.mem_Icc.mp (neat _ hs (high_spec (ne S hs)).1)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a.1,ul S hs⟩,Finset.mem_Icc.mpr ⟨vr S hs,b.2⟩⟩
  let B := ((D\E).image fun p => (p.1-1,p.2+1)).filter (close c t)
  refine ⟨K,sub,B,Finset.card_pos.mpr ⟨c,Finset.mem_Icc.mpr ⟨lc,cr⟩⟩,
    ?_,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  · have cc : B.card≤(D\E).card := (Finset.card_filter_le ..).trans Finset.card_image_le
    have count : (inner F c t).card+B.card≤D.card := by
      have num : E.card=(inner F c t).card := endpoints inc
      rw [←num,Nat.add_comm]
      exact (Nat.add_le_add_right cc _).trans_eq (Finset.card_sdiff_add_card_eq_card inside)
    have size : X.card+Y.card=2*t+2+1-K.card := by
      simp only [X,Y,K,Int.card_Icc]
      omega
    rw [←size]
    rw [Finset.card_product] at count
    refine (Nat.mul_le_mul_left 4 count).trans ?_
    zify
    nlinarith only [sq_nonneg ((X.card:ℤ)-Y.card)]
  intro S hs away
  have out (z) (hz : z∈S) : z<L ∨ R<z := by
    by_contra! h
    exact away ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_Icc.mpr h⟩⟩
  let H := S.filter fun z => z<L
  let G := S.filter fun z => R<z
  obtain ⟨a,ha⟩ := meets_of_mem law (subset F 1 (inc v)) (ne _ v) S hs
  obtain ⟨b,hb⟩ := meets_of_mem law (subset F 1 (inc u)) (ne _ u) S hs
  obtain ⟨as',av⟩ := Finset.mem_inter.mp ha
  obtain ⟨bs,bu⟩ := Finset.mem_inter.mp hb
  have ah : a∈H := Finset.mem_filter.mpr ⟨as',
    (out a as').resolve_right (not_lt_of_ge ((high_spec (ne V v)).2 _ av))⟩
  have bg : b∈G := Finset.mem_filter.mpr ⟨bs,
    (out b bs).resolve_left (not_lt_of_ge ((low_spec (ne U u)).2 _ bu))⟩
  let x := High H
  let y := Low G
  have ax : a≤x := (high_spec ⟨a,ah⟩).2 _ ah
  have yb : y≤b := (low_spec ⟨b,bg⟩).2 _ bg
  have la := (Finset.mem_Icc.mp (neat _ v av)).1
  have br := (Finset.mem_Icc.mp (neat _ u bu)).2
  obtain ⟨xs,xl⟩ := Finset.mem_filter.mp (high_spec ⟨a,ah⟩).1
  obtain ⟨ys,ry⟩ := Finset.mem_filter.mp (low_spec ⟨b,bg⟩).1
  change x<L at xl
  change R<y at ry
  have gap (z) (hz : z∈S) (l : x<z) (r : z<y) : False := by
    rcases out z hz with e|e
    · exact l.not_ge ((high_spec ⟨a,ah⟩).2 z (Finset.mem_filter.mpr ⟨hz,e⟩))
    exact r.not_ge ((low_spec ⟨b,bg⟩).2 z (Finset.mem_filter.mpr ⟨hz,e⟩))
  have valid : close c t (x,y) :=
    ⟨Finset.mem_Icc.mpr (by dsimp;omega),Finset.mem_Icc.mpr (by dsimp;omega),xl.trans_le lc,cr.trans_lt ry⟩
  refine ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(x+1,y-1),Finset.mem_sdiff.mpr ⟨?_,?_⟩,by simp⟩,valid⟩,xs,ys,fun z h l r => (gap z h l r).elim⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by dsimp;omega),Finset.mem_Icc.mpr (by dsimp;omega)⟩
  intro m
  obtain ⟨T,ht,e⟩ := Finset.mem_image.mp m
  obtain ⟨z,hz⟩ := meets_of_mem law (subset F 1 (inc ht)) (ne T ht) S hs
  obtain ⟨zs,zt⟩ := Finset.mem_inter.mp hz
  have eq := Prod.mk.inj e
  have := (low_spec (ne T ht)).2 _ zt
  have := (high_spec (ne T ht)).2 _ zt
  exact gap z zs (by omega) (by omega)

end JSP233.GradeSquare

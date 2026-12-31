module

public import Erdos272.Graded.N294.GradeSquarePair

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

def span (c : ℤ) (t : ℕ) := Finset.Icc (c-t) (c+t)

private theorem edge {a b : ℕ} (eq : a+b=n+1) (fit : 2*t≤n+1) :
    a*b-(a-t)*(b-t)≤t*(n+1-t) := by
  have aux {u v : ℕ} (size : u+v=n+1) (le : u≤t) : u*v≤t*(n+1-t) := by
    zify [show t≤n+1 by omega] at *
    nlinarith only [mul_nonneg (show (0:ℤ)≤t-(u:ℤ) by omega) (show (0:ℤ)≤v-(t:ℤ) by omega),size]
  by_cases lt : a<t
  · exact (Nat.sub_le ..).trans (aux eq lt.le)
  by_cases rt : b<t
  · exact (Nat.sub_le ..).trans ((Nat.mul_comm ..).le.trans (aux (by omega) rt.le))
  apply Nat.sub_le_iff_le_add.mpr
  zify [show t≤n+1 by omega,le_of_not_gt lt,le_of_not_gt rt]
  nlinarith only [congrArg (fun u : ℤ => u*t) (show (a:ℤ)+b=n+1 by omega)]

/-- Keep intervals extending at least t sites beyond the common root
on each side. The two extreme intervals cover one long continuous segment. -/
theorem spread (law : Legal (Ground n) F) (cm : c∈Ground n)
    (root : ∀ S∈StepAP F 1,c∈S) (fit : 2*t+r≤n)
    (many : 4*(t*(n+1-t))+(n+1-2*t-r)^2<4*(StepAP F 1).card) :
    ∃ I∈StepAP F 1,∃ J∈StepAP F 1,span c t⊆I∩J ∧ n≤(I∪J).card+r := by
  let U := StepAP F 1
  let A := U.filter fun S => Low S≤c-t ∧ c+t≤High S
  have sub : A⊆U := Finset.filter_subset _ _
  let B := U.filter fun S => ¬(Low S≤c-t ∧ c+t≤High S)
  have inc : B⊆U := Finset.filter_subset _ _
  have size : A.card+B.card=U.card := Finset.card_filter_add_card_filter_not ..
  let X := Finset.Icc 1 c
  let Y := Finset.Icc c (n:ℤ)
  let V := Finset.Icc 1 (c-(t:ℤ))
  let W := Finset.Icc (c+(t:ℤ)) (n:ℤ)
  have cc := (mem_ground n c).mp cm
  have XY : X.card+Y.card=n+1 := by simp only [X,Y,Int.card_Icc];omega
  have bound : B.card≤t*(n+1-t) := by
    have m : V ×ˢ W⊆X ×ˢ Y := by
      intro p hp
      obtain ⟨l,h⟩ := Finset.mem_product.mp hp
      obtain ⟨a,b⟩ := Finset.mem_Icc.mp l
      obtain ⟨u,v⟩ := Finset.mem_Icc.mp h
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,v⟩⟩
    have u : B.image (fun S => (Low S,High S))⊆(X ×ˢ Y)\(V ×ˢ W) := by
      intro p hp
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
      have a := low_spec (show S.Nonempty from ⟨c,root S (inc hs)⟩)
      have b := high_spec (show S.Nonempty from ⟨c,root S (inc hs)⟩)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
        ⟨((mem_ground n _).mp (law.1 _ (subset F 1 (inc hs)) a.1)).1,a.2 _ (root S (inc hs))⟩,
        Finset.mem_Icc.mpr ⟨b.2 _ (root S (inc hs)),((mem_ground n _).mp
        (law.1 _ (subset F 1 (inc hs)) b.1)).2⟩⟩,?_⟩
      intro h
      obtain ⟨v,w⟩ := Finset.mem_product.mp h
      exact (Finset.mem_filter.mp hs).2 ⟨(Finset.mem_Icc.mp v).2,(Finset.mem_Icc.mp w).1⟩
    have num := Finset.card_le_card u
    rw [endpoints inc,Finset.card_sdiff_of_subset m,Finset.card_product,Finset.card_product,
        show V.card=X.card-t by simp only [V,X,Int.card_Icc];omega,
        show W.card=Y.card-t by simp only [W,Y,Int.card_Icc];omega] at num
    exact num.trans (edge XY (by omega))
  change 4*(t*(n+1-t))+(n+1-2*t-r)^2<4*U.card at many
  have ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨I,hi,lo⟩ := Finset.exists_min_image A Low ne
  obtain ⟨J,hj,up⟩ := Finset.exists_max_image A High ne
  have wide (S) (hs : S∈A) : span c t⊆S := by
    obtain ⟨a,l,h⟩ := Finset.mem_filter.mp hs
    rw [CoverWindow.segment a]
    exact Finset.Icc_subset_Icc l h
  refine ⟨I,sub hi,J,sub hj,Finset.subset_inter (wide _ hi) (wide _ hj),?_⟩
  let L := Finset.Icc (Low I) (c-(t:ℤ))
  let R := Finset.Icc (c+(t:ℤ)) (High J)
  have count : A.image (fun S => (Low S,High S))⊆L ×ˢ R := by
    intro p hp
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨lo S hs,(Finset.mem_filter.mp hs).2.1⟩,
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hs).2.2,up S hs⟩⟩
  have q := Finset.card_le_card count
  rw [endpoints sub,Finset.card_product] at q
  have large : n+1-2*t-r<L.card+R.card := by
    by_contra! sm
    have sq := Nat.pow_le_pow_left sm 2
    have x : 4*(L.card*R.card)≤(L.card+R.card)^2 := by
      zify
      nlinarith only [sq_nonneg ((L.card:ℤ)-R.card)]
    omega
  have u : Finset.Icc (Low I) (High J)⊆I∪J := by
    intro z hz
    obtain ⟨l,h⟩ := Finset.mem_Icc.mp hz
    rcases le_total z c with a|a
    · exact Finset.mem_union_left _ (by
        rw [CoverWindow.segment (sub hi)]
        exact Finset.mem_Icc.mpr ⟨l,a.trans ((high_spec ⟨c,root I (sub hi)⟩).2 _ (root I (sub hi)))⟩)
    exact Finset.mem_union_right _ (by
      rw [CoverWindow.segment (sub hj)]
      exact Finset.mem_Icc.mpr ⟨((low_spec ⟨c,root J (sub hj)⟩).2 _ (root J (sub hj))).trans a,h⟩)
  have lim := Finset.card_le_card u
  have top := (Finset.mem_filter.mp hi).2.1
  have bot := (Finset.mem_filter.mp hj).2.2
  simp only [L,R,Int.card_Icc] at large lim
  omega

end JSP233.GradeSquare

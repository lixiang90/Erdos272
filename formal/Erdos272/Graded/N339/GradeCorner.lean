module

public import Erdos272.Graded.N400.GradeInvoice
public import Erdos272.Counting.N3400.CoverSites

@[expose] public section
namespace JSP233.GradeCorner
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n d r : ℕ} {F A : Finset (Finset ℤ)}

abbrev middle (n r : ℕ) := Finset.Icc ((r:ℤ)+1) ((n:ℤ)-r)

def Covered (n r : ℕ) (F : Finset (Finset ℤ)) : Prop :=
  ∃ I∈StepAP F 1, middle n r⊆I

theorem endpoints (sub : A⊆StepAP F d) :
    (A.image fun S => (Low S,High S)).card=A.card := by
  apply Finset.card_image_of_injOn
  intro S hs T ht eq
  obtain ⟨p,hp⟩ := ap_at (sub hs)
  obtain ⟨q,hq⟩ := ap_at (sub ht)
  exact same_step_equal_of_endpoints (isAP_nonempty (is_ap (sub hs)))
    (isAP_nonempty (is_ap (sub ht))) hp hq
    (congrArg Prod.fst eq) (congrArg Prod.snd eq)

private theorem area {a b x y k : ℕ} (lr : a+b=n+1)
    (xl : x=min a r) (yr : y=min b r) (thin : 5*r≤2*(n+1))
    (count : k+x*y≤a*b) : 4*k+4*r^2≤(n+1)^2 := by
  have edge : (n+1-r)^2+4*r^2≤(n+1)^2 := by
    have le : r≤n+1 := by omega
    have h := Nat.mul_le_mul_left r thin
    zify [le] at *
    nlinarith only [h]
  by_cases aa : a<r
  · have bb : r≤b := by omega
    rw [xl,yr,min_eq_left aa.le,min_eq_right bb] at count
    have ki : k≤a*(b-r) := by rw [Nat.mul_sub];omega
    apply le_trans _ edge
    rw [←show a+(b-r)=n+1-r by omega]
    zify
    nlinarith only [ki,sq_nonneg ((a:ℤ)-(b-r:ℕ))]
  by_cases bb : b<r
  · rw [xl,yr,min_eq_right (by omega),min_eq_left bb.le] at count
    have ki : k≤(a-r)*b := by rw [Nat.sub_mul];omega
    apply le_trans _ edge
    rw [←show a-r+b=n+1-r by omega]
    zify
    nlinarith only [ki,sq_nonneg (((a-r:ℕ):ℤ)-b)]
  rw [xl,yr,min_eq_right (by omega),min_eq_right (by omega)] at count
  rw [←lr]
  zify
  nlinarith only [count,sq_nonneg ((a:ℤ)-b)]

/-- Deleting the outer corner of the endpoint rectangle costs r²
cells, including the case of a common point near an edge. -/
theorem full (law : Legal (Ground n) F) (thin : 5*r≤2*(n+1))
    (many : (n+1)^2<4*(StepAP F 1).card+4*r^2) : Covered n r F := by
  let U := StepAP F 1
  have ne : U.Nonempty := by
    apply Finset.card_pos.mp
    have le := Nat.pow_le_pow_left (show 2*r≤n+1 by omega) 2
    change (n+1)^2<4*U.card+4*r^2 at many
    nlinarith only [le,many]
  obtain ⟨c,cm,through⟩ := common_root law ne
  have cc := (mem_ground n _).mp cm
  let X := Finset.Icc 1 c
  let Y := Finset.Icc c (n:ℤ)
  let R := Finset.Icc 1 (min c (r:ℤ))
  let T := Finset.Icc (max c ((n:ℤ)+1-r)) (n:ℤ)
  let E := U.image fun S => (Low S,High S)
  have inc : E⊆X ×ˢ Y := by
    intro p hp
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    have a := low_spec (isAP_nonempty (is_ap hs))
    have b := high_spec (isAP_nonempty (is_ap hs))
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨((mem_ground n _).mp (law.1 _ (subset F 1 hs) a.1)).1,a.2 _ (through S hs)⟩,
      Finset.mem_Icc.mpr ⟨b.2 _ (through S hs),((mem_ground n _).mp
        (law.1 _ (subset F 1 hs) b.1)).2⟩⟩
  have sub : R ×ˢ T⊆X ×ˢ Y := by
    intro p hp
    obtain ⟨h,j⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp h).1,(Finset.mem_Icc.mp h).2.trans (min_le_left ..)⟩,
      Finset.mem_Icc.mpr ⟨(le_max_left ..).trans (Finset.mem_Icc.mp j).1,(Finset.mem_Icc.mp j).2⟩⟩
  by_contra no
  have sep : Disjoint E (R ×ˢ T) := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h,j⟩ := Finset.mem_product.mp ht
    have lo : Low S≤r := (Finset.mem_Icc.mp h).2.trans (min_le_right ..)
    have hi : (n:ℤ)+1-r≤High S := (le_max_right ..).trans (Finset.mem_Icc.mp j).1
    apply no
    refine ⟨S,hs,?_⟩
    rw [CoverWindow.segment hs]
    intro z hz
    have := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr (by omega)
  have size := Finset.card_le_card (Finset.union_subset inc sub)
  rw [Finset.card_union_of_disjoint sep,Finset.card_product,Finset.card_product] at size
  have same : E.card=(StepAP F 1).card := endpoints (Finset.Subset.refl _)
  rw [same] at size
  apply many.not_ge
  apply area (a:=X.card) (b:=Y.card) _ _ _ thin size <;>
    simp only [X,Y,R,T,Int.card_Icc] <;> omega

end JSP233.GradeCorner

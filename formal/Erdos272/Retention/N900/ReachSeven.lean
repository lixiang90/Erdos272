module

public import Erdos272.Retention.N1050.CrowdedFee
public import Erdos272.Retention.N900.ReachHead
public import Erdos272.Arithmetic.N2100.ExclusiveSquare

@[expose] public section
namespace JSP233.ReachSeven
open FocalExterior (Spec extra head)
open StarCompletion APGeometry APCount41 HarmonicAbel29 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private theorem unit_count {N c L R : ℕ} {U : Finset (Finset ℤ)}
    (cl : c ≤ L) (cr : c ≤ R) (rn : R ≤ N)
    (ground : ∀ S ∈ U, S ⊆ Ground N) (miss : ∀ S ∈ U, (c : ℤ) ∉ S)
    (prog : ∀ S ∈ U, IsAP S ∧ Step S = 1)
    (ends : ∀ S ∈ U, Low S ≤ (L : ℤ) ∧ (R : ℤ) ≤ High S) :
    U.card ≤ (L-c)*(N-R+1) := by
  let f (S : Finset ℤ) := (Low S, High S)
  have rep (S : Finset ℤ) (hS : S ∈ U) : ∃ p : ℤ, APAt 1 p S := by
    obtain ⟨_,p,hp⟩ := actual_step (prog S hS).1
    exact ⟨p, by simpa only [(prog S hS).2,Nat.cast_one] using hp⟩
  have maps : Set.MapsTo f (↑U : Set (Finset ℤ))
      ((Finset.Icc ((c : ℤ)+1) (L : ℤ)).product (Finset.Icc (R : ℤ) (N : ℤ))) := by
    intro S hS
    have ne := isAP_nonempty (prog S hS).1
    obtain ⟨p,hp⟩ := rep S hS
    obtain ⟨hl,hr⟩ := ends S hS
    have left : (c : ℤ) < Low S := by
      by_contra h
      exact miss S hS (apAt_fill hp (low_spec ne).1 (high_spec ne).1
        (by omega) (by omega) (one_dvd _))
    have right := (mem_ground N _).mp (ground S hS (high_spec ne).1)
    change (Low S,High S) ∈ (Finset.Icc ((c : ℤ)+1) (L : ℤ)).product (Finset.Icc (R : ℤ) (N : ℤ))
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hl⟩,
      Finset.mem_Icc.mpr ⟨hr,right.2⟩⟩
  have inj : Set.InjOn f (↑U : Set (Finset ℤ)) := by
    intro S hS T hT eq
    obtain ⟨p,hp⟩ := rep S hS
    obtain ⟨q,hq⟩ := rep T hT
    exact same_step_equal_of_endpoints (d := 1) (isAP_nonempty (prog S hS).1)
      (isAP_nonempty (prog T hT).1) hp hq (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have left : (Finset.Icc ((c : ℤ)+1) (L : ℤ)).card = L-c := by rw [Int.card_Icc]; omega
  have right : (Finset.Icc (R : ℤ) (N : ℤ)).card = N-R+1 := by rw [Int.card_Icc]; omega
  calc
    U.card ≤ ((Finset.Icc ((c : ℤ)+1) (L : ℤ)).product (Finset.Icc (R : ℤ) (N : ℤ))).card :=
      Finset.card_le_card_of_injOn f maps inj
    _ = _ := by simp [left,right]

private theorem endpoints {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T S : Finset ℤ}
    (g : RootModel291012.Start N c L R F P T)
    (hS : S ∈ F) (ap : IsAP S) (miss : (c : ℤ) ∉ S) :
    Low S ≤ (L : ℤ) ∧ (R : ℤ) ≤ High S := by
  have ret : S ∈ Retained N 12 F :=
    Finset.mem_sdiff.mpr ⟨hS,fun h => (Finset.mem_filter.mp h).2.1 ap⟩
  obtain ⟨⟨x,hx,hxl⟩,y,hy,hry⟩ := g.outside S ret miss
  have ne := isAP_nonempty ap
  exact ⟨((low_spec ne).2 _ hx).trans hxl,hry.trans ((high_spec ne).2 _ hy)⟩

open CrowdedFee (left right)

/-- After the first increase of the minimum size there are at most
seven possible steps. The exterior estimate may still use eleven. -/
def Cut (F : Finset (Finset ℤ)) (c m : ℕ) (y : ℝ) : Prop :=
  y=0 ∨ (m=11 ∧ y=46/1000 ∧ ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S≤7)

theorem actual_progressions (m : ℕ) (z : ℝ) (spec : Spec m z) {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (g : RootModel291012.Start N c L R F P T) {y : ℝ} (short : Cut F c m y)
    {k j : ℕ} (kl : k≤L) (need : k=0 ∨ 2≤m)
    (shift : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S=2 → (R:ℤ)≤High S → (k:ℤ)≤Low S)
    (jl : j≤L) (need3 : j=0 ∨ 3≤m)
    (third : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S=3 → (R:ℤ)≤High S → (j:ℤ)≤Low S)
    (up : ∀ S∈F,IsAP S → (c:ℤ)∉S → Step S≤m) :
    ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ)-extra m ((L:ℝ)+(N-R))+k*((N:ℝ)-R)/4+j*((N:ℝ)-R)/9 ≤
      (1+z-y)*L*((N : ℝ)-R)-c*((N : ℝ)-R)+left z*L+right z*((N:ℝ)-R)-c+2 := by
  let A := Avoiders (F.filter IsAP) (c : ℤ)
  let U := A.filter (fun S => Step S=1)
  let V := A.filter (fun S => Step S≠1)
  have mem (S : Finset ℤ) (hS : S ∈ A) : S ∈ F ∧ IsAP S ∧ (c : ℤ) ∉ S := by
    obtain ⟨hAP,hc⟩ := Finset.mem_filter.mp hS
    exact ⟨(Finset.mem_filter.mp hAP).1,(Finset.mem_filter.mp hAP).2,hc⟩
  have ends (S : Finset ℤ) (hS : S ∈ A) : Low S ≤ (L : ℤ) ∧ (R : ℤ) ≤ High S := by
    obtain ⟨hSF,hAP,miss⟩ := mem S hS
    exact endpoints g hSF hAP miss
  have usub : U ⊆ A := Finset.filter_subset _ _
  have vsub : V ⊆ A := Finset.filter_subset _ _
  have u := unit_count g.root_left.le (g.root_left.le.trans g.left_right) g.right_ground
    (fun S hS => g.legal.1 S (mem S (usub hS)).1) (fun S hS => (mem S (usub hS)).2.2)
    (fun S hS => ⟨(mem S (usub hS)).2.1,(Finset.mem_filter.mp hS).2⟩)
    (fun S hS => ends S (usub hS))
  have subF : V ⊆ F := fun _ h => (mem _ (vsub h)).1
  have legalV : Legal (Ground N) V :=
    ⟨fun S hS => g.legal.1 S (subF hS),fun S hS T hT => g.legal.2 S (subF hS) T (subF hT)⟩
  rcases short with rfl|⟨rfl,rfl,seven⟩
  · have v := ReachHead.head m z spec kl need (by
      intro S hs d
      obtain ⟨u,v,h⟩ := mem S (vsub hs)
      exact shift S u v h d (ends S (vsub hs)).2) jl need3 (by
      intro S hs d
      obtain ⟨u,v,h⟩ := mem S (vsub hs)
      exact third S u v h d (ends S (vsub hs)).2) g.right_ground legalV (fun S hS => (mem S (vsub hS)).2.1) (by
      intro S hS
      obtain ⟨hs,ap,miss⟩ := mem S (vsub hS)
      have pos := (actual_step ap).1
      have ne : Step S ≠ 1 := (Finset.mem_filter.mp hS).2
      exact Finset.mem_Icc.mpr ⟨by omega,up S hs ap miss⟩)
      (fun S hS => ends S (vsub hS))
    have part : (U.card : ℝ)+V.card=A.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (fun S => Step S=1)
    have ur : (U.card : ℝ) ≤ ((L : ℝ)-c)*((N : ℝ)-R+1) := by
      have ur' : (U.card : ℝ) ≤ ((L-c)*(N-R+1) : ℕ) := by exact_mod_cast u
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub g.root_left.le,
        Nat.cast_sub g.right_ground] using ur'
    change (A.card : ℝ)-_+_+_ ≤ _
    simp only [sub_zero]
    by_cases zero : z=0
    · have one : m=1 := by
        rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          first | rfl | norm_num at zero
      have eq : V=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro S hs
        obtain ⟨h,ap,miss⟩ := mem S (vsub hs)
        have pos := (actual_step ap).1
        have bound := up S h ap miss
        have ne : Step S ≠ 1 := (Finset.mem_filter.mp hs).2
        omega
      rw [eq,Finset.card_empty,Nat.cast_zero] at part
      rw [zero,one,show k=0 by omega,show j=0 by omega,Nat.cast_zero]
      norm_num [left,right,extra]
      linarith only [part,ur]
    rw [left,right,ite_eq_right zero,ite_eq_right zero]
    linarith only [part,ur,v]
  have eq : z=85758209/153679680 := by
    rcases spec with h|h|h|h|h|h <;> first | exact h.2 | exfalso; have := h.1; omega
  subst z
  let X := V.filter (fun S => Step S≤6)
  let Y := V.filter (fun S => ¬Step S≤6)
  have low : X⊆V := Finset.filter_subset _ _
  have high : Y⊆V := Finset.filter_subset _ _
  have loc {H} (inc : H⊆V) : Legal (Ground N) H :=
    ⟨fun S hs => legalV.1 S (inc hs),fun S hs T ht => legalV.2 S (inc hs) T (inc ht)⟩
  have six : Spec 6 (61/144+1/25+1/36) := .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
  have x := ReachHead.head 6 _ six kl (.inr (by decide)) (by
    intro S hs d
    obtain ⟨u,v,h⟩ := mem S (vsub (low hs))
    exact shift S u v h d (ends S (vsub (low hs))).2) jl (.inr (by decide)) (by
    intro S hs d
    obtain ⟨u,v,h⟩ := mem S (vsub (low hs))
    exact third S u v h d (ends S (vsub (low hs))).2) g.right_ground (loc low)
    (fun S hS => (mem S (vsub (low hS))).2.1) (by
      intro S hS
      obtain ⟨hs,ap,miss⟩ := mem S (vsub (low hS))
      have pos := (actual_step ap).1
      have ne : Step S ≠ 1 := (Finset.mem_filter.mp (low hS)).2
      exact Finset.mem_Icc.mpr ⟨by omega,(Finset.mem_filter.mp hS).2⟩)
    (fun S hS => ends S (vsub (low hS)))
  have y := ActualExterior208.actual_same_step_endpoint_width (d:=7) g.right_ground (loc high)
    (fun S hs => isAP_nonempty (mem S (vsub (high hs))).2.1) (by
      intro S hs
      obtain ⟨h,ap,miss⟩ := mem S (vsub (high hs))
      have top := seven S h ap miss
      have bottom : ¬Step S≤6 := (Finset.mem_filter.mp hs).2
      obtain ⟨_,p,hp⟩ := actual_step ap
      exact ⟨p,by simpa only [show Step S=7 by omega] using hp⟩)
    (fun S hs => ends S (vsub (high hs)))
  have xy : (X.card:ℝ)+Y.card=V.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=V) (fun S => Step S≤6)
  have part : (U.card : ℝ)+V.card=A.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (fun S => Step S=1)
  have ur : (U.card : ℝ) ≤ ((L : ℝ)-c)*((N : ℝ)-R+1) := by
    have ur' : (U.card : ℝ) ≤ ((L-c)*(N-R+1) : ℕ) := by exact_mod_cast u
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub g.root_left.le,
      Nat.cast_sub g.right_ground] using ur'
  change (A.card : ℝ)-_+_+_ ≤ _
  have rn := sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast g.right_ground)
  have lp := Nat.cast_nonneg (α:=ℝ) L
  norm_num [left,right,extra] at x y ⊢
  linarith only [lp,rn,mul_nonneg lp rn,part,ur,x,y,xy]

#print axioms actual_progressions
end
end JSP233.ReachSeven

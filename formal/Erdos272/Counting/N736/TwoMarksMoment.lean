module

public import Erdos272.Retention.N1050.CrowdedFee
public import Erdos272.Arithmetic.N736.TwoMarksSquare
public import Erdos272.Retention.N850.ChainSeven
public import Erdos272.Counting.N20258.ProgressionTail20258
public import Erdos272.Arithmetic.N2100.ExclusiveSquare

@[expose] public section
namespace JSP233.TwoMarksMoment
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

open ChainHead (left right factor)


open TwoMarksSquare (excess)
open APClasses88404 ProgressionLengths20258

/-- The longer the shortest avoider, the less the high steps cost.
The two ranges below are 7 through 11 and 5 through 6. -/
def Cut (F : Finset (Finset ℤ)) (c m : ℕ) (y : ℝ) : Prop :=
  y=0 ∨ ∃ t,
    ((m=11 ∧ y=65/1000 ∧ t=62) ∨ (m=11 ∧ y=66/1000 ∧ t=94) ∨
     (m=6 ∧ y=67/1000 ∧ t=106)) ∧ ∀ S∈F,(c:ℤ)∉S → t<S.card

private theorem tails {a m t N : ℕ} {Y : Finset (Finset ℤ)}
    (hi : N<750) (ht : 1≤t) (legal : Legal (Ground N) Y)
    (step : ∀ S∈Y,IsAP S ∧ Step S∈Finset.Ioc a m)
    (large : ∀ S∈Y,t<S.card) :
    Y.card≤∑ d∈Finset.Ioc a m,tail (748/d) t := by
  have map : Set.MapsTo Step Y (Finset.Ioc a m) := fun S h => (step S h).2
  rw [Finset.card_eq_sum_card_fiberwise map]
  have enlarged : Legal (Ground 749) Y := by
    refine ⟨?_,legal.2⟩
    intro S hs z hz
    have := (mem_ground N _).mp (legal.1 S hs hz)
    exact (mem_ground 749 _).mpr (by omega)
  apply Finset.sum_le_sum
  intro d hd
  have pos := (Finset.mem_Ioc.mp hd).1
  have inc : Y.filter (fun S => Step S=d)⊆StepAP Y d := by
    intro S hs
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨h,(step S h).1,by have := large S h;omega,e⟩
  exact (Finset.card_le_card inc).trans (ProgressionTail20258.actual_step_tail
    (by decide : 1≤749) (by omega : 0<d) enlarged (fun S hs => large S (subset Y d hs)))

private theorem choose {m t : ℕ} {y z : ℝ} (spec : Spec m z)
    (test : (m=11 ∧ y=65/1000 ∧ t=62) ∨ (m=11 ∧ y=66/1000 ∧ t=94) ∨
      (m=6 ∧ y=67/1000 ∧ t=106)) :
    ∃ (a : ℕ) (b : ℝ), 3≤a ∧ Spec a b ∧ b≤z-y ∧ factor z=1 ∧
      (∀ w : ℝ,0≤w → extra a w≤extra m w) ∧
      ((∑ d∈Finset.Ioc a m,tail (748/d) t:ℕ):ℝ)≤excess y := by
  have six : Spec 6 (61/144+1/25+1/36) := .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
  have four : Spec 4 (61/144) := .inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  rcases test with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have eq : z=85758209/153679680 := by
      rcases spec with h|h|h|h|h|h <;> first | exact h.2 | exfalso; have := h.1; omega
    subst z
    refine ⟨6,_,by decide,six,by norm_num,by norm_num [factor],?_,?_⟩
    · intro w hw; norm_num [extra]; linarith
    · rw [show (∑ d∈Finset.Ioc 6 11,tail (748/d) 62)=1935 by decide +kernel]
      norm_num [excess]
  · have eq : z=85758209/153679680 := by
      rcases spec with h|h|h|h|h|h <;> first | exact h.2 | exfalso; have := h.1; omega
    subst z
    refine ⟨6,_,by decide,six,by norm_num,by norm_num [factor],?_,?_⟩
    · intro w hw; norm_num [extra]; linarith
    · rw [show (∑ d∈Finset.Ioc 6 11,tail (748/d) 94)=91 by decide +kernel]
      norm_num [excess]
  · have eq : z=61/144+1/25+1/36 := by
      rcases spec with h|h|h|h|h|h <;> first | exact h.2 | exfalso; have := h.1; omega
    subst z
    refine ⟨4,_,by decide,four,by norm_num,by norm_num [factor],?_,?_⟩
    · intro w hw; norm_num [extra]; linarith
    · rw [show (∑ d∈Finset.Ioc 4 6,tail (748/d) 106)=1180 by decide +kernel]
      norm_num [excess]

theorem actual_progressions (m : ℕ) (z : ℝ) (spec : Spec m z) {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (g : RootModel291012.Start N c L R F P T) (hi : N<750) {y : ℝ} (short : Cut F c m y)
    {k j : ℕ} (kl : k≤L) (need : k=0 ∨ 2≤m)
    (shift : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S=2 → (R:ℤ)≤High S → (k:ℤ)≤Low S)
    (jl : j≤L) (need3 : j=0 ∨ 3≤m)
    (third : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S=3 → (R:ℤ)≤High S → (j:ℤ)≤Low S)
    (up : ∀ S∈F,IsAP S → (c:ℤ)∉S → Step S≤m) :
    ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ)-extra m ((L:ℝ)+(N-R))+k*((N:ℝ)-R)/4+j*((N:ℝ)-R)/9 ≤
      (1+z-y)*L*((N : ℝ)-R)-c*((N : ℝ)-R)+left z*L+right z*((N:ℝ)-R)-c+2+excess y := by
  rcases short with rfl|⟨t,test,large⟩
  · simpa [show excess 0=0 by norm_num [excess]] using (ChainSeven.actual_progressions m z spec g (y:=0) (.inl rfl)
      kl need shift jl need3 third up)
  have minimum : 1≤t := by rcases test with h|h|h <;> omega
  obtain ⟨a,b,three,small,save,fz,edge,fee⟩ := choose spec test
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
  let X := V.filter (fun S => Step S≤a)
  let Y := V.filter (fun S => ¬Step S≤a)
  have low : X⊆V := Finset.filter_subset _ _
  have high : Y⊆V := Finset.filter_subset _ _
  have loc {H} (inc : H⊆V) : Legal (Ground N) H :=
    ⟨fun S hs => legalV.1 S (inc hs),fun S hs T ht => legalV.2 S (inc hs) T (inc ht)⟩
  have x := ChainHead.head a b small kl (.inr (by omega)) (by
    intro S hs d
    obtain ⟨u,v,h⟩ := mem S (vsub (low hs))
    exact shift S u v h d (ends S (vsub (low hs))).2) jl (.inr (by omega)) (by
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
  have tailBound : (Y.card:ℝ)≤excess y := by
    refine le_trans (Nat.cast_le.mpr (tails hi minimum (loc high) ?_ ?_)) fee
    · intro S hs
      obtain ⟨h,ap,miss⟩ := mem S (vsub (high hs))
      exact ⟨ap,Finset.mem_Ioc.mpr ⟨lt_of_not_ge (Finset.mem_filter.mp hs).2,up S h ap miss⟩⟩
    · intro S hs
      obtain ⟨h,_,miss⟩ := mem S (vsub (high hs))
      exact large S h miss
  have xy : (X.card:ℝ)+Y.card=V.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=V) (fun S => Step S≤a)
  have part : (U.card : ℝ)+V.card=A.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (fun S => Step S=1)
  have ur : (U.card : ℝ) ≤ ((L : ℝ)-c)*((N : ℝ)-R+1) := by
    have ur' : (U.card : ℝ) ≤ ((L-c)*(N-R+1) : ℕ) := by exact_mod_cast u
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub g.root_left.le,
      Nat.cast_sub g.right_ground] using ur'
  change (A.card : ℝ)-_+_+_ ≤ _
  have rn := sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast g.right_ground)
  have lp := Nat.cast_nonneg (α:=ℝ) L
  have h := add_nonneg lp rn
  unfold left right
  rw [fz]
  linarith only [part,ur,x,tailBound,xy,edge _ h,
    mul_le_mul_of_nonneg_right save (mul_nonneg lp rn),
    mul_le_mul_of_nonneg_right (ChainHead.limit b) h]

#print axioms actual_progressions
end
end JSP233.TwoMarksMoment

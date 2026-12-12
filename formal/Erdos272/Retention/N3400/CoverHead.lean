module

public import Erdos272.Retention.N3400.CoverExterior

@[expose] public section
namespace JSP233.CoverExterior
open StarCompletion APGeometry APCount41 HarmonicAbel29 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def extra (m : ℕ) (w : ℝ) := if m=11 then 103*w/100+8 else if m=4 then w/12+1 else 0

theorem head (m : ℕ) (z : ℝ) (spec : Spec m z) {N L R : ℕ} {U : Finset (Finset ℤ)}
    {k : ℕ} (kl : k≤L) (need : k=0 ∨ 2≤m)
    (shift : ∀ S∈U, Step S=2 → (k:ℤ)≤Low S)
    (rn : R ≤ N) (legal : Legal (Ground N) U)
    (ap : ∀ S ∈ U, IsAP S) (steps : ∀ S ∈ U, Step S ∈ Finset.Icc 2 m)
    (ends : ∀ S ∈ U, Low S ≤ (L : ℤ) ∧ (R : ℤ) ≤ High S) :
    (U.card : ℝ) + k*((N:ℝ)-R)/4 ≤ z*L*((N : ℝ)-R)+((L : ℝ)+(N-R))+2+extra m ((L:ℝ)+(N-R)) := by
  let b : ℝ := (N : ℝ)-R
  let w : ℝ := (L : ℝ)+b
  have b0 : 0 ≤ b := sub_nonneg.mpr (by exact_mod_cast rn)
  have maps : Set.MapsTo Step (↑U : Set (Finset ℤ)) (Finset.Icc 2 m) := steps
  have part : (U.card : ℝ) = ∑ d ∈ Finset.Icc 2 m, ((U.filter (fun S => Step S=d)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise maps
  have each (d : ℕ) : ((U.filter (fun S => Step S=d)).card : ℝ) +
      (if d=2 then k*b/4 else 0) ≤
      (L : ℝ)*b/(d : ℝ)^2+w/d+1 := by
    let V := U.filter (fun S => Step S=d)
    have sub : V ⊆ U := Finset.filter_subset _ _
    have legalV : Legal (Ground N) V :=
      ⟨fun S hS => legal.1 S (sub hS),fun S hS T hT => legal.2 S (sub hS) T (sub hT)⟩
    by_cases two : d=2
    · subst d
      have h := CoverParity.width (d:=2) rn legalV (fun S hs => isAP_nonempty (ap S (sub hs))) (by
        intro S hs
        obtain ⟨_,p,hp⟩ := actual_step (ap S (sub hs))
        exact ⟨p,by simpa only [(Finset.mem_filter.mp hs).2] using hp⟩) kl
        (fun S hs => shift S (sub hs) (Finset.mem_filter.mp hs).2) (fun S hs => ends S (sub hs))
      rw [if_pos rfl]
      change (V.card:ℝ)+_≤_
      dsimp only [w,b]
      norm_num at h ⊢
      linarith only [h]
    rw [if_neg two,add_zero]
    apply ActualExterior208.actual_same_step_endpoint_width rn legalV
      (fun S hS => isAP_nonempty (ap S (sub hS)))
    · intro S hS
      obtain ⟨_,p,hp⟩ := actual_step (ap S (sub hS))
      exact ⟨p, by simpa only [(Finset.mem_filter.mp hS).2] using hp⟩
    · exact fun S hS => ends S (sub hS)
  have coeff : (∑ d ∈ Finset.Icc (2 : ℕ) m, (1 : ℝ)/(d : ℝ)) ≤ (if m=11 then 203/100 else if m=4 then 13/12 else 1) ∧ (Finset.Icc 2 m : Finset ℕ).card≤(if m=11 then 10 else if m=4 then 3 else 2) := by
    rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · norm_num
    · norm_num
    · rw [show Finset.Icc 2 3 = ({2,3} : Finset ℕ) by decide]
      norm_num
    · rw [show Finset.Icc 2 4 = ({2,3,4} : Finset ℕ) by decide]
      norm_num
    · rw [show Finset.Icc 2 11 = ({2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
      norm_num
  obtain ⟨lin,count⟩ := coeff
  have quad := spec.sum.le
  have sum := Finset.sum_le_sum (s := Finset.Icc 2 m) (fun d _ => each d)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',←part] at sum
  have lhs : (if 2∈Finset.Icc 2 m then k*b/4 else 0)=k*b/4 := by
    rcases need with rfl|le
    · simp
    · rw [if_pos (Finset.mem_Icc.mpr ⟨le_rfl,le⟩)]
  rw [lhs] at sum
  simp only [div_eq_mul_inv,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,mul_one] at sum
  simp only [one_div] at quad lin
  have q := mul_le_mul_of_nonneg_left quad (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) b0)
  have e := mul_le_mul_of_nonneg_left lin (show 0 ≤ w by dsimp [w]; positivity)
  change (U.card:ℝ)+k*b/4 ≤ z*(L : ℝ)*b+w+2+extra m w
  have card : ((Finset.Icc 2 m).card:ℝ)≤(if m=11 then 10 else if m=4 then 3 else 2) := by
    split_ifs at count ⊢ <;> exact_mod_cast count
  unfold extra
  split_ifs at e card ⊢ <;> linarith only [sum,q,e,card]

/-- An interval that misses the root and reaches the right fringe must start
strictly to the right of the root. Each choice of its two endpoints is unique. -/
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

/-- Count the progressions in the original family that omit the retained root,
with the loss from the left endpoint of the unit class kept explicitly. -/
theorem actual_progressions (m : ℕ) (z : ℝ) (spec : Spec m z) {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (g : RootModel291012.Start N c L R F P T)
    {k : ℕ} (kl : k≤L) (need : k=0 ∨ 2≤m)
    (shift : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S=2 → (R:ℤ)≤High S → (k:ℤ)≤Low S)
    (up : ∀ S∈F,IsAP S → (c:ℤ)∉S → Step S≤m) :
    ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ)+k*((N:ℝ)-R)/4 ≤
      (1+z)*L*((N : ℝ)-R)-c*((N : ℝ)-R)+4*((L : ℝ)+(N-R))+11 := by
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
  have v := head m z spec kl need (by
    intro S hs d
    obtain ⟨u,v,h⟩ := mem S (vsub hs)
    exact shift S u v h d (ends S (vsub hs)).2) g.right_ground legalV (fun S hS => (mem S (vsub hS)).2.1) (by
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
  have rn : (R : ℝ) ≤ N := by exact_mod_cast g.right_ground
  change (A.card : ℝ)+_ ≤ _
  have ex : extra m ((L:ℝ)+(N-R))≤2*((L:ℝ)+(N-R))+9 := by
    unfold extra
    split_ifs <;> linarith only [rn,Nat.cast_nonneg (α:=ℝ) L]
  linarith only [part,ur,v,ex,rn,Nat.cast_nonneg (α := ℝ) c,Nat.cast_nonneg (α := ℝ) L]

#print axioms actual_progressions

end
end JSP233.CoverExterior

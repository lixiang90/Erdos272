module

public import Erdos272.Counting.N5600.GridObstruction

@[expose] public section
namespace JSP233.GridTight
open StarCompletion APGeometry APCount41 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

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

/-- Once all avoiding APs have density above 44 percent, even step two
leaves only two endpoint strips of width 12 percent, up to rounding. -/
theorem bound {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 5600≤N) (g : RootModel291012.Start N c L R F P T)
    (up : ∀ S∈F,IsAP S → (c:ℤ)∉S → Step S≤2)
    (large : ∀ S∈F,(c:ℤ)∉S → 44*N<100*S.card) :
    ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤
      ((L:ℝ)-c)*((N:ℝ)-R+1)+(N:ℝ)^2/250 := by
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
  have step (S) (hs : S∈V) : Step S=2 := by
    obtain ⟨h,ap,miss⟩ := mem S (vsub hs)
    have := up S h ap miss
    have := (actual_step ap).1
    have : Step S≠1 := (Finset.mem_filter.mp hs).2
    omega
  let b := 3*N/25+2
  have v : V.card≤(b/2+1)*((N-(N-b))/2+1) := by
    apply APExterior50.actual_same_step_endpoint_rectangle legalV
      (fun S hs => isAP_nonempty (mem S (vsub hs)).2.1)
    · intro S hs
      obtain ⟨_,p,h⟩ := actual_step (mem S (vsub hs)).2.1
      exact ⟨p,by simpa only [step S hs] using h⟩
    · intro S hs
      obtain ⟨h,ap,miss⟩ := mem S (vsub hs)
      have sub := g.legal.1 S h
      have low := (mem_ground N _).mp (sub (low_spec (isAP_nonempty ap)).1)
      have high := (mem_ground N _).mp (sub (high_spec (isAP_nonempty ap)).1)
      have size := large S h miss
      have span := (ShortAP208.actual_root_position sub ap (by omega) (low_spec (isAP_nonempty ap)).1).2.2.2
      rw [step S hs] at span
      dsimp only [b]; omega
  have fit : 250*V.card≤N^2 := by
    have z := Nat.mul_le_mul (show 1000*(b/2+1)≤61*N by unfold b; omega)
      (show 1000*((N-(N-b))/2+1)≤61*N by unfold b; omega)
    nlinarith only [z,v,sq_nonneg N]
  have bill : 250*(V.card:ℝ)≤(N:ℝ)^2 := by exact_mod_cast fit
  have part : (U.card : ℝ)+V.card=A.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (fun S => Step S=1)
  have ur : (U.card : ℝ) ≤ ((L : ℝ)-c)*((N : ℝ)-R+1) := by
    have ur' : (U.card : ℝ) ≤ ((L-c)*(N-R+1) : ℕ) := by exact_mod_cast u
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub g.root_left.le,
      Nat.cast_sub g.right_ground] using ur'
  change (A.card:ℝ) ≤ _
  linarith only [part,ur,bill]

#print axioms bound
end
end JSP233.GridTight

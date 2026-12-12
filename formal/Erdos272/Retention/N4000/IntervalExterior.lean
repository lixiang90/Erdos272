module

public import Erdos272.Counting.N8500.FibreExterior
public import Erdos272.Retention.N5600.GridRoot

@[expose] public section
namespace JSP233.IntervalExterior
open StarCompletion APGeometry APCount41 HarmonicAbel29 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def Spec (m : ℕ) (z : ℝ) := (m=1 ∧ z=0) ∨ (m=2 ∧ z=1/4) ∨ (m=3 ∧ z=13/36) ∨ (m=4 ∧ z=61/144)

theorem Spec.sum {m : ℕ} {z : ℝ} (spec : Spec m z) :
    (∑ d∈Finset.Icc 2 m,(1:ℝ)/(d:ℝ)^2)=z := by
  rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num
  · norm_num
  · rw [show Finset.Icc 2 3 = ({2,3} : Finset ℕ) by decide]
    norm_num
  · rw [show Finset.Icc 2 4 = ({2,3,4} : Finset ℕ) by decide]
    norm_num

theorem tail (m : ℕ) (z : ℝ) (spec : Spec m z) {N c R : ℕ} {F : Finset (Finset ℤ)}
    (root : (c:ℤ)∈Ground N) (rn : R≤N) (law : Legal (Ground N) F)
    (ap : ∀ S∈F, IsAP S) (through : ∀ S∈F,(c:ℤ)∈S)
    (steps : ∀ S∈F,m+1≤Step S)
    (ends : ∀ S∈F,Low S≠(c:ℤ) ∧ (R:ℤ)≤High S) :
    (F.card:ℝ)≤(129/200-z)*c*((N:ℝ)-R)+(c:ℝ)*(Harmonic c-1) := by
  have pos : 1≤c := by have := (mem_ground N _).mp root; omega
  have maps : Set.MapsTo Step F (Finset.Icc (m+1) c) := by
    intro S hs
    obtain ⟨_,_,p⟩ := actual_step (ap S hs)
    have le := low_spec (isAP_nonempty (ap S hs))
    have gt := lt_of_le_of_ne (le.2 _ (through S hs)) (ends S hs).1
    have low := (mem_ground N _).mp (law.1 S hs le.1)
    have b := Int.le_of_dvd (sub_pos.mpr gt) (apAt_dvd_sub p le.1 (through S hs))
    exact Finset.mem_Icc.mpr ⟨steps S hs,by omega⟩
  have each (d : ℕ) (_ : d∈Finset.Icc (m+1) c) :
      ((F.filter (fun S => Step S=d)).card:ℝ)≤
      (c:ℝ)*((N:ℝ)-R)*(1/(d:ℝ)^2)+(c:ℝ)*(1/(d:ℝ)) := by
    let G := F.filter (fun S => Step S=d)
    have sub : G⊆F := Finset.filter_subset _ _
    have card := FibreExterior.rectangle (F:=G) (d:=d) root
      ⟨fun S hs => law.1 S (sub hs),fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
      (fun S hs => through S (sub hs)) (by
        intro S hs
        obtain ⟨_,p,h⟩ := actual_step (ap S (sub hs))
        exact ⟨p,by simpa only [(Finset.mem_filter.mp hs).2] using h⟩)
      (fun S hs => ends S (sub hs))
    have cardR : (G.card:ℝ)≤((c/d:ℕ):ℝ)*((((N-R)/d:ℕ):ℝ)+1) := by exact_mod_cast card
    have b := Nat.cast_div_le (α:=ℝ) (m:=N-R) (n:=d)
    rw [Nat.cast_sub rn] at b
    apply (cardR.trans (mul_le_mul (Nat.cast_div_le (α:=ℝ) (m:=c) (n:=d))
      (add_le_add_left b 1) (by positivity) (by positivity))).trans
    apply le_of_eq
    ring
  have h := Finset.sum_le_sum each
  rw [←Nat.cast_sum,←Finset.card_eq_sum_card_fiberwise maps,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum] at h
  have one : 1≤m := by rcases spec with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have sub : Finset.Icc (m+1) c⊆Finset.Icc 2 c := by
    intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  have harm : (∑ d∈Finset.Icc (m+1) c,(1:ℝ)/(d:ℝ))≤Harmonic c-1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans_eq
      (APTail208.harmonic_tail_two pos)
  have eq : (∑ d∈Finset.Icc 2 m,(1:ℝ)/(d:ℝ)^2)=z := spec.sum
  have parts : Finset.Icc (m+1) c = Finset.Icc 2 (max m c) \ Finset.Icc 2 m := by
    ext t
    simp only [Finset.mem_Icc,Finset.mem_sdiff]
    omega
  have reciprocal : (∑ d∈Finset.Icc (m+1) c,(1:ℝ)/(d:ℝ)^2)≤129/200-z := by
    rw [parts]
    have inc := Finset.Icc_subset_Icc_right (a:=2) (le_max_left m c)
    have add := Finset.sum_sdiff (f:=fun d : ℕ => (1:ℝ)/(d:ℝ)^2) inc
    linarith only [add,eq,EndpointExterior55.reciprocal_square_tail_two (max m c)]
  have q := mul_le_mul_of_nonneg_left reciprocal
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr (show (R:ℝ)≤N by exact_mod_cast rn)))
  linarith only [q,h,mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) c)]

def extra (m : ℕ) (w : ℝ) := if m=4 then w/12+1 else 0

theorem head (m : ℕ) (z : ℝ) (spec : Spec m z) {N L R : ℕ} {U : Finset (Finset ℤ)}
    (rn : R ≤ N) (legal : Legal (Ground N) U)
    (ap : ∀ S ∈ U, IsAP S) (steps : ∀ S ∈ U, Step S ∈ Finset.Icc 2 m)
    (ends : ∀ S ∈ U, Low S ≤ (L : ℤ) ∧ (R : ℤ) ≤ High S) :
    (U.card : ℝ) ≤ z*L*((N : ℝ)-R)+((L : ℝ)+(N-R))+2+extra m ((L:ℝ)+(N-R)) := by
  let b : ℝ := (N : ℝ)-R
  let w : ℝ := (L : ℝ)+b
  have b0 : 0 ≤ b := sub_nonneg.mpr (by exact_mod_cast rn)
  have maps : Set.MapsTo Step (↑U : Set (Finset ℤ)) (Finset.Icc 2 m) := steps
  have part : (U.card : ℝ) = ∑ d ∈ Finset.Icc 2 m, ((U.filter (fun S => Step S=d)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise maps
  have each (d : ℕ) : ((U.filter (fun S => Step S=d)).card : ℝ) ≤
      (L : ℝ)*b/(d : ℝ)^2+w/d+1 := by
    let V := U.filter (fun S => Step S=d)
    have sub : V ⊆ U := Finset.filter_subset _ _
    have legalV : Legal (Ground N) V :=
      ⟨fun S hS => legal.1 S (sub hS),fun S hS T hT => legal.2 S (sub hS) T (sub hT)⟩
    apply ActualExterior208.actual_same_step_endpoint_width rn legalV
      (fun S hS => isAP_nonempty (ap S (sub hS)))
    · intro S hS
      obtain ⟨_,p,hp⟩ := actual_step (ap S (sub hS))
      exact ⟨p, by simpa only [(Finset.mem_filter.mp hS).2] using hp⟩
    · exact fun S hS => ends S (sub hS)
  have coeff : (∑ d ∈ Finset.Icc (2 : ℕ) m, (1 : ℝ)/(d : ℝ)) ≤ (if m=4 then 13/12 else 1) ∧ (Finset.Icc 2 m : Finset ℕ).card≤(if m=4 then 3 else 2) := by
    rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · norm_num
    · norm_num
    · rw [show Finset.Icc 2 3 = ({2,3} : Finset ℕ) by decide]
      norm_num
    · rw [show Finset.Icc 2 4 = ({2,3,4} : Finset ℕ) by decide]
      norm_num
  obtain ⟨lin,count⟩ := coeff
  have quad := spec.sum.le
  have sum := Finset.sum_le_sum (s := Finset.Icc 2 m) (fun d _ => each d)
  rw [←part] at sum
  simp only [div_eq_mul_inv,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,mul_one] at sum
  simp only [one_div] at quad lin
  have q := mul_le_mul_of_nonneg_left quad (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) b0)
  have e := mul_le_mul_of_nonneg_left lin (show 0 ≤ w by dsimp [w]; positivity)
  change _ ≤ z*(L : ℝ)*b+w+2+extra m w
  have card : ((Finset.Icc 2 m).card:ℝ)≤(if m=4 then 3 else 2) := by
    split <;> split at count <;> first | contradiction | exact_mod_cast count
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
    (up : ∀ S∈F,IsAP S → (c:ℤ)∉S → Step S≤m) :
    ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤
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
  have v := head m z spec g.right_ground legalV (fun S hS => (mem S (vsub hS)).2.1) (by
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
  change (A.card : ℝ) ≤ _
  have ex : extra m ((L:ℝ)+(N-R))≤(L:ℝ)+(N-R)+1 := by
    unfold extra
    split <;> linarith only [rn,Nat.cast_nonneg (α:=ℝ) L]
  linarith only [part,ur,v,ex,rn,Nat.cast_nonneg (α := ℝ) c,Nat.cast_nonneg (α := ℝ) L]

#print axioms actual_progressions
#print axioms tail
end
end JSP233.IntervalExterior

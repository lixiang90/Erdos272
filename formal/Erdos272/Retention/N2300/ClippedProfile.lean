module

public import Erdos272.Retention.N2300.ClippedBasic
public import Erdos272.Retention.N2300.ClippedPrepare
public import Erdos272.Retention.N2300.ClippedExterior
public import Erdos272.Arithmetic.N2300.ClippedSquare

@[expose] public section
namespace JSP233.ClippedProfile
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50
open HarmonicAbel29 LocalRecovery208 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The unit-step estimate keeps the gain from the distance L-c. -/
def Gates (N c L R : ℕ) (k h e : ℝ) : Prop :=
  ShortSupplyProfile20258.alpha*(L:ℝ)^2+(3/25)*L*((L:ℝ)-c)-
    ShortSupplyProfile20258.kappa*c*((N:ℝ)-R)+((N:ℝ)-R)^2/2 ≤
    (187/20)*N+(k+1/2)*L-(1259/100-h/2)*c-Width N L R+882+e

private theorem cost_bound {c : ℕ} (pos : 1≤c) (hi : c<2^11) :
    Harmonic (max c 50)-Harmonic c/2≤823/200 := by
  by_cases h : 50≤c
  · rw [max_eq_left h]
    have hc := HarmonicSharp39.actual_harmonic_tight c 11 hi
    norm_num only [Nat.cast_ofNat] at hc
    linarith only [hc]
  rw [max_eq_right (by omega : c≤50)]
  have a := HarmonicSharp39.actual_harmonic_tight 31 5 (by decide)
  have d := harmonic_mono pos
  rw [show Harmonic 1=1 by norm_num [Harmonic]] at d
  have e := RootHeight20258.harmonic_tangent 40 32 (by decide)
  have f := RootHeight20258.harmonic_tangent 50 41 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.reduceSub] at a e f
  linarith only [a,d,e,f]

/-- Charge the first m steps by their two endpoints and all larger
steps by their common root. The split keeps the sign of the mixed term. -/
theorem early {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 2300≤N) (hi : N<2600) (g : Start N c L R F P T) {m : ℕ} {z p : ℝ}
    (gap : p=0 ∨ (ClippedExterior.Saving m p ∧ ¬ClippedExterior.EvenRoot F c))
    (spec : CoverExterior.Spec m z) (steps : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S≤m)
    (small : L<2^11) (coef : DyadicWidth20258.coefficient L≤79/2) :
    ClippedSquare.Gate N L ((N:ℝ)-R) c z p ((Omitted N c F).card+CoverExterior.extra m (Width N L R)) := by
  let G := GenericRecovery291012.Readded N 12 F (c:ℤ)
  have sub : G⊆F := Finset.sdiff_subset
  have hG := ProfileCount67702.readded_legal g
  have hs := GenericRecovery291012.actual_retained_subset_readded N 12 F (c:ℤ)
  have sm := ReaddedShort67702.actual_small_twoend g.root_mem g.root_left g.left_right
    g.right_ground hG (hs g.right_member) g.right_avoids g.right_lower
    (hs g.left_member) g.left_avoids g.left_upper (by
      intro S hS
      obtain ⟨mem,_,sz⟩ := actual_small_AP_member hS
      by_contra miss
      have := ClippedRoot.actual_omitter_size lo (by omega) g.legal g.near_card g.root (sub mem) miss
      omega)
  have smallR : ((SmallAP G).card:ℝ)≤2*(N:ℝ)+ (-(N:ℝ)/2-(L:ℝ)/2-Width N L R+c+1) := by
    dsimp only [Width]
    linarith only [sm]
  have hm := fun S hS => actual_EX_endpoints hG g.root_left (hs g.right_member) g.right_lower
    (ProfileCount67702.readded_outside g) (S:=S) hS
  have legal : Legal (Ground N) (EX (PreparedAP G c L) R) :=
    ⟨fun S hS => hG.1 S (hm S hS).1,fun S hS T hT => hG.2 S (hm S hS).1 T (hm T hT).1⟩
  let A := EX (PreparedAP G c L) R
  let U := A.filter (fun S => Step S≤m)
  let V := A.filter (fun S => ¬Step S≤m)
  have su : U⊆A := Finset.filter_subset _ _
  have sv : V⊆A := Finset.filter_subset _ _
  have loc {H} (inc : H⊆A) : Legal (Ground N) H :=
    ⟨fun S hs => legal.1 S (inc hs),fun S hs T ht => legal.2 S (inc hs) T (inc ht)⟩
  have u := CoverExterior.head m z spec (Nat.zero_le L) (.inl rfl)
    (fun S hs _ => le_trans (by norm_num : ((0:ℕ):ℤ)≤1)
      ((mem_ground N _).mp (legal.1 S (su hs) (low_spec (isAP_nonempty (hm S (su hs)).2.1)).1)).1) g.right_ground (loc su)
    (fun S hs => (hm S (su hs)).2.1)
    (fun S hs => Finset.mem_Icc.mpr ⟨(hm S (su hs)).2.2.2.1,(Finset.mem_filter.mp hs).2⟩)
    (fun S hs => (hm S (su hs)).2.2.2.2)
  have rootV (S) (hs : S∈V) : (c:ℤ)∈S := by
    obtain ⟨mem,ap,_⟩ := hm S (sv hs)
    by_contra miss
    exact (Finset.mem_filter.mp hs).2 (steps S (sub mem) ap miss)
  have v := ClippedExterior.tail m z spec (p:=p) (by
    rcases gap with e|⟨a,h⟩
    · exact Or.inl e
    · exact Or.inr ⟨a,fun S hs hh => h ⟨S,sub (hm S (sv hs)).1,(hm S (sv hs)).2.1,hh,rootV S hs⟩⟩)
    g.root_mem g.right_ground (loc sv)
    (fun S hs => (hm S (sv hs)).2.1) (by
      intro S hs
      obtain ⟨mem,ap,_⟩ := hm S (sv hs)
      by_contra miss
      exact (Finset.mem_filter.mp hs).2 (steps S (sub mem) ap miss))
    (fun _ hs => Nat.lt_of_not_ge (Finset.mem_filter.mp hs).2)
    (fun S hs => ⟨(actual_prepared_AP_member (Finset.mem_filter.mp (sv hs)).1).2.2.2.1,
      (hm S (sv hs)).2.2.2.2.2⟩)
  have part : (U.card:ℝ)+V.card=A.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=A) (fun S => Step S≤m)
  let adj := (129/200-z)*((c:ℝ)-L)*((N:ℝ)-R)-p*c*((N:ℝ)-R)+(c:ℝ)*(Harmonic (max c 50)-1)+Width N L R+2+CoverExterior.extra m (Width N L R)
  have hex : (A.card:ℝ) ≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
      (1:ℝ)*N-Harmonic N*Width N L R+adj := by
    simp only [Nat.cast_zero,zero_mul,zero_div,add_zero] at u
    dsimp only [Width,adj]
    linarith only [u,v,part]
  have raw := ClippedPrepare.raw g (by omega : 19≤N) hi smallR hex
  have mem := (mem_ground N (c:ℤ)).mp g.root_mem
  have harm := cost_bound (c:=c) (by omega) (by have := g.root_left; omega)
  have hl := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg (α:=ℝ) L)
  have cost := mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) c)
  unfold DyadicWidth20258.coefficient at hl
  dsimp only [ClippedSquare.Gate,Recovery208.WidthProfile,MiddleCost,
    CovarianceScalar213.Polynomial,GeometryCost,Width,adj] at raw ⊢
  linarith only [raw,hl,cost,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) N]

theorem profile {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 2300≤N) (hi : N<2600) (g : Start N c L R F P T) (unit : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S=1)
    {k h : ℝ} (coef : DyadicWidth20258.coefficient L≤k) (harm : Harmonic c≤h) :
    Gates N c L R k h (Omitted N c F).card := by
  let G := GenericRecovery291012.Readded N 12 F (c:ℤ)
  have sub : G⊆F := Finset.sdiff_subset
  have hG := ProfileCount67702.readded_legal g
  have hs := GenericRecovery291012.actual_retained_subset_readded N 12 F (c:ℤ)
  have sm := ReaddedShort67702.actual_small_twoend g.root_mem g.root_left g.left_right
    g.right_ground hG (hs g.right_member) g.right_avoids g.right_lower
    (hs g.left_member) g.left_avoids g.left_upper (by
      intro S hS
      obtain ⟨mem,_,sz⟩ := actual_small_AP_member hS
      by_contra miss
      have := ClippedRoot.actual_omitter_size lo (by omega) g.legal g.near_card g.root (sub mem) miss
      omega)
  have smallR : ((SmallAP G).card:ℝ)≤2*(N:ℝ)+ (-(N:ℝ)/2-(L:ℝ)/2-Width N L R+c+1) := by
    dsimp only [Width]
    linarith only [sm]
  have hm := fun S hS => actual_EX_endpoints hG g.root_left (hs g.right_member) g.right_lower
    (ProfileCount67702.readded_outside g) (S:=S) hS
  have legal : Legal (Ground N) (EX (PreparedAP G c L) R) :=
    ⟨fun S hS => hG.1 S (hm S hS).1,fun S hS T hT => hG.2 S (hm S hS).1 T (hm T hT).1⟩
  have ex := FibreExterior.total g.root_mem g.right_ground legal (fun S hS => (hm S hS).2.1) (by
    intro S hS
    obtain ⟨m,ap,_,big,_,_⟩ := hm S hS
    by_contra miss
    have one := unit S (sub m) ap miss
    omega) (fun S hS => (hm S hS).2.2.2.1) (fun S hS =>
      ⟨(actual_prepared_AP_member (Finset.mem_filter.mp hS).1).2.2.2.1,(hm S hS).2.2.2.2.2⟩)
  let adj := (129/200:ℝ)*((c:ℝ)-L)*((N:ℝ)-R)+(c:ℝ)*(Harmonic c-1)
  have hex : ((EX (PreparedAP G c L) R).card:ℝ) ≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
      (1:ℝ)*N-Harmonic N*Width N L R+adj := by
    dsimp only [Width,adj]
    linarith only [ex]
  have raw := ClippedPrepare.raw g (by omega : 19≤N) hi smallR hex
  have hl := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg (α:=ℝ) L)
  have cost := mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) c)
  unfold DyadicWidth20258.coefficient at hl
  dsimp only [Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,Recovery208.WidthProfile,
    MiddleCost,CovarianceScalar213.Polynomial,GeometryCost,Width,adj] at raw ⊢
  linarith only [raw,hl,cost,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) N]

#print axioms early
#print axioms profile
end
end JSP233.ClippedProfile

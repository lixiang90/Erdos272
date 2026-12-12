module

public import Erdos272.Retention.N7000.TripleBasic

@[expose] public section
namespace JSP233.TripleProfile
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50
open HarmonicAbel29 LocalRecovery208 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One estimate retains the root coordinate for the supply inequalities.
The other projects the width after using the high endpoint count. -/
def Gates (N c L R : ℕ) (e : ℝ) : Prop :=
  ShortSupplyProfile20258.alpha*(L:ℝ)^2-ShortSupplyProfile20258.kappa*c*((N:ℝ)-R)+((N:ℝ)-R)^2/2 ≤
    (21/2)*N+(419/10)*L-6*c-Width N L R+882+e

theorem profile {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 7000≤N) (hi : N<7500) (lr : L<R) (g : Start N c L R F P T) (unit : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S=1)
    (small : L<2^11) (coef : DyadicWidth20258.coefficient L≤207/5) :
    Gates N c L R (Omitted N c F).card ∧
    ∀ x h : ℝ, Harmonic c≤h → 31/4≤h →
    DyadicWidth20258.coefficient L-Harmonic L+h ≤ x+281/25 →
    (2:ℝ)*L/5+11≤(N:ℝ)-R →
    (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
      (21/2)*N+x*L-Width N L R+882+(Omitted N c F).card := by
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
      have := TripleRoot.actual_omitter_size lo (by omega) g.legal g.near_card g.root (sub mem) miss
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
  constructor
  · have early := WeightBasic.raw g (by omega : 19≤N) (by omega) smallR hex
    have harm := (HarmonicSharp39.actual_harmonic_tight c 11 (by have := g.root_left; omega)).trans
      (by norm_num : _ ≤ (823:ℝ)/100)
    have hl := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg (α:=ℝ) L)
    have cost := mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) c)
    unfold DyadicWidth20258.coefficient at hl
    dsimp only [Gates,ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa,Recovery208.WidthProfile,
      MiddleCost,CovarianceScalar213.Polynomial,GeometryCost,Width,adj] at early ⊢
    linarith only [early,hl,cost,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) N]
  intro x h high low price edge
  have raw := DoubleProfile.raw g (by omega : 19≤N) (by omega) lr smallR hex
  have rn : (R:ℝ) ≤ N := by exact_mod_cast g.right_ground
  have hu : (c:ℝ) ≤ L := by exact_mod_cast g.root_left.le
  have uterm := mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) c)
  have hc := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (α:=ℝ) L)
  unfold DyadicWidth20258.coefficient at hc
  dsimp only [Recovery208.WidthProfile,MiddleCost,CovarianceScalar213.Polynomial,
    GeometryCost,Width,adj] at raw ⊢
  have save := mul_nonneg (sub_nonneg.mpr hu)
    (show 0≤(129/200)*((N:ℝ)-R)-(L:ℝ)/4+h-59/4 by
      linarith only [edge,low,Nat.cast_nonneg (α:=ℝ) L])
  linarith only [raw,hc,uterm,hu,rn,save,Nat.cast_nonneg (α:=ℝ) c,
    Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) N]

#print axioms profile
end
end JSP233.TripleProfile

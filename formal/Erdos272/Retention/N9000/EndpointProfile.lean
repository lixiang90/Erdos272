module

public import Erdos272.Retention.N9000.EndpointPrepare

@[expose] public section
namespace JSP233.EndpointProfile
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50
open HarmonicAbel29 LocalRecovery208 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem local_price {L : ℕ} (pos : 1≤L) (small : L<2^11) :
    DyadicWidth20258.coefficient L-Harmonic L ≤ 3313/100 := by
  have one : (1:ℝ)≤L := by exact_mod_cast pos
  have log := Real.log_le_log (show (0:ℝ)<L by linarith only [one])
    (show (L:ℝ)≤2^11 by exact_mod_cast small.le)
  rw [Real.log_pow] at log
  have two : Real.log 2≤7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have up : Real.log L≤77/10 := by norm_num at log; linarith only [log,two]
  have sq := pow_le_pow_left₀ (Real.log_nonneg one) up 2
  have harm : Harmonic L≤823/100 :=
    (HarmonicSharp39.actual_harmonic_tight L 11 small).trans (by norm_num)
  unfold DyadicWidth20258.coefficient
  linarith only [up,sq,harm]

/-- A large right fringe pays for the gap in the count at the left endpoint. -/
theorem profile {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 9000≤N) (hi : N<10000) (lr : L<R) (g : Start N c L R F P T) (unit : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S=1)
    (small : L<2^11) (edge : (2:ℝ)*L/5+10≤(N:ℝ)-R) :
    (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
      (1103/100)*N+23*L+(677/100)*Width N L R+882+(Omitted N c F).card := by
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
      have := SpacingRoot.actual_omitter_size lo (by omega) g.legal g.near_card g.root (sub mem) miss
      omega)
  have smallR : ((SmallAP G).card:ℝ)≤2*(N:ℝ)+ (-(N:ℝ)/2-(L:ℝ)/2-Width N L R+c+1) := by
    dsimp only [Width]
    linarith only [sm]
  have hm := fun S hS => actual_EX_endpoints hG g.root_left (hs g.right_member) g.right_lower
    (ProfileCount67702.readded_outside g) (S:=S) hS
  have legal : Legal (Ground N) (EX (PreparedAP G c L) R) :=
    ⟨fun S hS => hG.1 S (hm S hS).1,fun S hS T hT => hG.2 S (hm S hS).1 T (hm T hT).1⟩
  have ex := EXGlobal67702.actual_four_width (by omega : 2000≤N) (g.root_left.le.trans g.left_right)
    g.right_ground legal (fun S hS => (hm S hS).2.1) (fun S hS => (hm S hS).2.2.1)
    (fun S hS => (hm S hS).2.2.2.1) (by
      intro S hS
      obtain ⟨m,ap,_,big,le,ge⟩ := hm S hS
      refine ⟨?_,ge⟩
      have hit : (c:ℤ)∈S := by
        by_contra miss
        have one := unit S (sub m) ap miss
        omega
      exact (low_spec (isAP_nonempty ap)).2 _ hit)
  let adj := (129/200:ℝ)*((c:ℝ)-L)*((N:ℝ)-R)+((c:ℝ)-L)*(Harmonic N-10493/5000)
  have hex : ((EX (PreparedAP G c L) R).card:ℝ) ≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
      (2/3)*N-(10493/5000)*Width N L R+adj := by
    dsimp only [Width,adj]
    linarith only [ex]
  have raw := EndpointProfile.raw g (by omega : 19≤N) hi lr smallR hex
  have rn : (R:ℝ) ≤ N := by exact_mod_cast g.right_ground
  have hu : (c:ℝ) ≤ L := by exact_mod_cast g.root_left.le
  have hN := harmonic N hi
  have uterm := mul_le_mul_of_nonneg_left hN
    (add_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr rn))
  have price := local_price (by have h := g.root_left; omega : 1≤L) small
  have hc := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (α:=ℝ) L)
  unfold DyadicWidth20258.coefficient at hc
  dsimp only [Recovery208.WidthProfile,MiddleCost,CovarianceScalar213.Polynomial,
    GeometryCost,Width,adj] at raw ⊢
  have save := mul_nonneg (sub_nonneg.mpr hu)
    (show 0≤(129/200)*((N:ℝ)-R)-(L:ℝ)/4-25/4 by
      linarith only [edge,Nat.cast_nonneg (α:=ℝ) L])
  linarith only [raw,hc,uterm,hu,rn,save,Nat.cast_nonneg (α:=ℝ) c,
    Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) N]

#print axioms profile
end
end JSP233.EndpointProfile

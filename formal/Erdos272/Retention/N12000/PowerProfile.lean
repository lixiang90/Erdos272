module

public import Erdos272.Counting.N67702.ProfileCount67702
public import Erdos272.Retention.N13906.FringeSupply
public import Erdos272.Retention.N12000.PowerDensity

@[expose] public section
namespace JSP233.PowerProfile
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50
open HarmonicAbel29 LocalRecovery208 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Count short progressions from both ends. For exterior progressions use the
left fringe first, and the root itself once nonunit avoiders are excluded. -/
theorem profile {N c L R u : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 11000≤N) (hi : N<2^14) (g : Start N c L R F P T) (uL : u≤L)
    (cond : u=L ∨ (u=c ∧ ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S=1))
    (k : ℝ) (price : DyadicWidth20258.coefficient L≤k) :
    (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
      (23/2)*N+(k+1/2)*L+(181/25)*Width N L R+873-c+(Omitted N c F).card+
      (129/200)*((u:ℝ)-L)*((N:ℝ)-R) := by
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
      have := RootPreparation20258.actual_omitter_size lo (by omega) g.legal g.near_card g.root (sub mem) miss
      omega)
  have smallR : ((SmallAP G).card:ℝ)≤2*(N:ℝ)+ (-(N:ℝ)/2-(L:ℝ)/2-Width N L R+c+1) := by
    dsimp only [Width]
    linarith only [sm]
  have hm := fun S hS => actual_EX_endpoints hG g.root_left (hs g.right_member) g.right_lower
    (ProfileCount67702.readded_outside g) (S:=S) hS
  have legal : Legal (Ground N) (EX (PreparedAP G c L) R) :=
    ⟨fun S hS => hG.1 S (hm S hS).1,fun S hS T hT => hG.2 S (hm S hS).1 T (hm T hT).1⟩
  have ex := EXGlobal67702.actual_four_width (by omega : 2000≤N) (uL.trans g.left_right)
    g.right_ground legal (fun S hS => (hm S hS).2.1) (fun S hS => (hm S hS).2.2.1)
    (fun S hS => (hm S hS).2.2.2.1) (by
      intro S hS
      obtain ⟨m,ap,_,big,le,ge⟩ := hm S hS
      refine ⟨?_,ge⟩
      rcases cond with eq|⟨eq,unit⟩
      · rw [eq]
        exact le
      · rw [eq]
        have hit : (c:ℤ)∈S := by
          by_contra miss
          have one := unit S (sub m) ap miss
          omega
        exact (low_spec (isAP_nonempty ap)).2 _ hit)
  let adj := (129/200:ℝ)*((u:ℝ)-L)*((N:ℝ)-R)+((u:ℝ)-L)*(Harmonic N-10493/5000)
  have hex : ((EX (PreparedAP G c L) R).card:ℝ) ≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
      (2/3)*N-(10493/5000)*Width N L R+adj := by
    dsimp only [Width,adj]
    linarith only [ex]
  have raw := RawProfile67702.actual_raw_with_bounds g (by omega : 19≤N)
    (by omega : N≤720896) smallR hex
  have rn : (R:ℝ) ≤ N := by exact_mod_cast g.right_ground
  have hu : (u:ℝ) ≤ L := by exact_mod_cast uL
  have hN : Harmonic N≤1033/100 := (HarmonicSharp39.actual_harmonic_tight N 14 hi).trans (by norm_num)
  have nterm := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α:=ℝ) N)
  have uterm := mul_le_mul_of_nonneg_left hN
    (add_nonneg (Nat.cast_nonneg (α:=ℝ) u) (sub_nonneg.mpr rn))
  have hc := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (α:=ℝ) L)
  unfold DyadicWidth20258.coefficient at hc
  dsimp only [Recovery208.WidthProfile,MiddleCost,CovarianceScalar213.Polynomial,
    GeometryCost,Width,adj] at raw ⊢
  linarith only [raw,hc,nterm,uterm,hu,rn,Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) N]

#print axioms profile
end
end JSP233.PowerProfile

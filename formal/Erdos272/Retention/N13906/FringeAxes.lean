module

public import Erdos272.Retention.N15853.DenseAxes
public import Erdos272.Retention.N20258.RootedSupply20258
public import Erdos272.Retention.N13906.FringeCost

@[expose] public section
namespace JSP233.FringeAxes
open StarCompletion HarmonicAbel29 DyadicWidth20258 RootModel291012 DenseAxes
open APGeometry APCount41 APPrepare49 PreparedClasses50 DenseDeletion40
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Apply the small AP estimate before taking either projection.  The retained
term -2N+L-2c saves nearly 2N at the first step. -/
theorem profile {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 19≤N) (hi : N<2^14) (g : Start N c L R F P T) :
    Recovery208.WidthProfile L (Width N L R) ≤ CovarianceFamily214.MiddleCost L+
      LocalRecovery208.GeometryCost N L (Width N L R)+(N:ℝ)/4+
        (Omitted N c F).card-2*N+L-2*c := by
  let G := GenericRecovery291012.Readded N 12 F (c : ℤ)
  have sub : G ⊆ F := Finset.sdiff_subset
  have law : Legal (Ground N) G :=
    ⟨fun S hS => g.legal.1 S (sub hS),fun S hS T hT => g.legal.2 S (sub hS) T (sub hT)⟩
  have small := ActualPreparation208.actual_small_AP_cut_count lo law
  have smallR : ((SmallAP G).card : ℝ) ≤ 2*N+0 := by
    exact_mod_cast (show (SmallAP G).card ≤ 2*N+0 by omega)
  have hsub := GenericRecovery291012.actual_retained_subset_readded N 12 F (c : ℤ)
  have ex := ActualExterior208.actual_prepared_EX_width law g.root_left g.right_ground
    (hsub g.right_member) g.right_lower (by
      intro S hs miss
      have mem : S ∈ Avoiders G (c:ℤ) := Finset.mem_filter.mpr ⟨hs,miss⟩
      dsimp only [G,GenericRecovery291012.Readded] at mem
      rw [TerminalDeficit51.actual_avoider_readdition N 12 F (c:ℤ)] at mem
      exact g.outside S (Finset.mem_filter.mp mem).1 miss)
  simpa only [zero_mul,sub_zero,add_zero] using
    RawProfile67702.actual_raw_with_bounds (alpha:=0) (beta:=0) (fee:=0) g lo
      (by omega : N≤720896) smallR (by simpa only [Width,zero_mul,sub_zero,add_zero] using ex)

private theorem coarse {n l w : ℝ} (lo : 13906 ≤ n) (hl : 0 ≤ l)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (1033/50)*n+58*l+(1033/100)*w+872) :
    l < 9*n/50 := by
  have hn : 0 ≤ n := by linarith only [lo]
  have b : (3359/40000)*l^2 ≤ (751/10)*l+(1033/50)*n+934 := by
    nlinarith only [p,sq_nonneg (w-(329/200)*l-1033/100),sq_nonneg l,hl,hn]
  by_contra! h
  have mono := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (3359/40000)*(l+9*n/50)-751/10 by linarith only [lo,h])
  nlinarith only [b,mono,mul_le_mul_of_nonneg_right lo hn,lo]

private theorem left {n l w : ℝ} (lo : 13906 ≤ n) (hl : 0 ≤ l)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (1033/50)*n+(471/10)*l+(1033/100)*w+872) :
    l < n/6 := by
  have hn : 0 ≤ n := by linarith only [lo]
  have b : (3359/40000)*l^2 ≤ (641/10)*l+(1033/50)*n+934 := by
    nlinarith only [p,sq_nonneg (w-(329/200)*l-1033/100),sq_nonneg l,hl,hn]
  by_contra! h
  have mono := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (3359/40000)*(l+n/6)-641/10 by linarith only [lo,h])
  nlinarith only [b,mono,mul_le_mul_of_nonneg_right lo hn,lo]

private theorem broad {n l w : ℝ} (lo : 13906 ≤ n) (hw : 0 ≤ w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (1033/50)*n+(471/10)*l+(1033/100)*w+872) :
    w < 28*n/100 := by
  have hn : 0 ≤ n := by linarith only [lo]
  have b : (2921/100000)*w^2 ≤ (373/10)*w+(1033/50)*n+1260 := by
    nlinarith only [p,sq_nonneg (2*(114959/80000)*l-(329/200)*w-471/10),sq_nonneg w,hw,hn]
  by_contra! h
  have mono := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (2921/100000)*(w+28*n/100)-373/10 by linarith only [lo,h])
  nlinarith only [b,mono,mul_le_mul_of_nonneg_right lo hn,lo]

private theorem width {n l w : ℝ} (lo : 13906 ≤ n) (hw : 0 ≤ w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (1591/100)*n+(471/10)*l+(1033/100)*w+872) :
    w < n/4 := by
  have hn : 0 ≤ n := by linarith only [lo]
  have b : (2921/100000)*w^2 ≤ (373/10)*w+(1591/100)*n+1260 := by
    nlinarith only [p,sq_nonneg (2*(114959/80000)*l-(329/200)*w-471/10),sq_nonneg w,hw,hn]
  by_contra! h
  have mono := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (2921/100000)*(w+n/4)-373/10 by linarith only [lo,h])
  nlinarith only [b,mono,mul_le_mul_of_nonneg_right lo hn,lo]

/-- The first projection locates the actual left endpoint below 4096, so the
second projection uses a smaller logarithmic coefficient on the same family. -/
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 13906 ≤ N) (hi : N < 2^14) (g : Start N c L R F P T) :
    (L : ℝ) < N/6 ∧ (L : ℝ)+((N : ℝ)-R) < N/4 := by
  have raw := profile (by omega) hi g
  have om := RootAvoiderCount20258.actual_omitted (by omega : 9000 ≤ N) (by omega : N < 2^16)
    g.root_mem g.legal g.near_card g.root
  have omR : ((TerminalDeficit51.OmittedAvoiders N 12 F (c : ℤ)).card : ℝ) ≤ 8*N := by exact_mod_cast om
  let w := (L : ℝ)+((N : ℝ)-R)
  have hw : 0 ≤ w := add_nonneg (Nat.cast_nonneg L) (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1 ≤ L := by have := g.root_left; omega
  have ln := g.left_right.trans g.right_ground
  have nlo : (13906 : ℝ) ≤ N := by exact_mod_cast lo
  have hN : Harmonic N ≤ 1033/100 := (HarmonicSharp39.actual_harmonic_tight N 14 hi).trans (by norm_num)
  have price (k r : ℝ) (hc : coefficient L ≤ k)
      (cost : ((TerminalDeficit51.OmittedAvoiders N 12 F (c:ℤ)).card:ℝ)≤r*N) :
      (114959/80000)*(L : ℝ)^2-(329/200)*L*w+w^2/2 ≤ (633/50+r)*N+(k+1)*L+(1033/100)*w+872 := by
    have ck := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) L)
    dsimp only [coefficient] at ck
    dsimp only [w] at *
    dsimp only [Recovery208.WidthProfile, CovarianceFamily214.MiddleCost, LocalRecovery208.GeometryCost,
      CovarianceScalar213.Polynomial, RootModel291012.Width,Omitted] at raw
    nlinarith only [raw,cost,ck,Nat.cast_nonneg (α:=ℝ) c,mul_le_mul_of_nonneg_right hN hw,
      mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α := ℝ) N)]
  have c14 : coefficient L ≤ 57 := (coefficient_at pos (show L < 2^14 by omega)).trans (by norm_num)
  have crude := coarse (w:=w) nlo (Nat.cast_nonneg (α:=ℝ) L) (by linarith only [price 57 8 c14 omR])
  have size : 50*L<9*N := by exact_mod_cast (show 50*(L:ℝ)<9*N by linarith only [crude])
  have c12 : coefficient L ≤ 461/10 := (coefficient_at pos (show L < 2^12 by omega)).trans (by norm_num)
  have le := left (w:=w) nlo (Nat.cast_nonneg (α:=ℝ) L) (by linarith only [price (461/10) 8 c12 omR])
  have w0 := broad (l:=L) nlo hw (by linarith only [price (461/10) 8 c12 omR])
  have fewer := FringeWindow.omitted lo (by omega) g le w0
  exact ⟨le,width (l:=L) nlo hw (by linarith only [price (461/10) (13/4) c12 fewer])⟩

#print axioms actual
end
end JSP233.FringeAxes

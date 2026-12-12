module

public import Erdos272.Retention.N13906.FringeAxes
public import Erdos272.Counting.N13906.FringeKernel
public import Erdos272.Retention.N13000.DivisorDensity

@[expose] public section
namespace JSP233.DivisorAxes
open StarCompletion HarmonicAbel29 DyadicWidth20258 RootModel291012 DenseAxes DenseDeletion40
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem coarse {n l w : ℝ} (lo : 13000 ≤ n) (hl : 0 ≤ l)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (1033/50)*n+58*l+(1033/100)*w+872) :
    l < 19*n/100 := by
  have hn : 0 ≤ n := by linarith only [lo]
  have b : (3359/40000)*l^2 ≤ (751/10)*l+(1033/50)*n+934 := by
    nlinarith only [p,sq_nonneg (w-(329/200)*l-1033/100),sq_nonneg l,hl,hn]
  by_contra! h
  have mono := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (3359/40000)*(l+19*n/100)-751/10 by linarith only [lo,h])
  nlinarith only [b,mono,mul_le_mul_of_nonneg_right lo hn,lo]

private theorem left {n l w : ℝ} (lo : 13000 ≤ n) (hl : 0 ≤ l)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (1033/50)*n+(471/10)*l+(1033/100)*w+872) :
    l < 43*n/250 := by
  have hn : 0 ≤ n := by linarith only [lo]
  have b : (3359/40000)*l^2 ≤ (641/10)*l+(1033/50)*n+934 := by
    nlinarith only [p,sq_nonneg (w-(329/200)*l-1033/100),sq_nonneg l,hl,hn]
  by_contra! h
  have mono := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (3359/40000)*(l+43*n/250)-641/10 by linarith only [lo,h])
  nlinarith only [b,mono,mul_le_mul_of_nonneg_right lo hn,lo]

private theorem broad {n l w : ℝ} (lo : 13000 ≤ n) (hw : 0 ≤ w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (1033/50)*n+(471/10)*l+(1033/100)*w+872) :
    w < 29*n/100 := by
  have hn : 0 ≤ n := by linarith only [lo]
  have b : (2921/100000)*w^2 ≤ (373/10)*w+(1033/50)*n+1260 := by
    nlinarith only [p,sq_nonneg (2*(114959/80000)*l-(329/200)*w-471/10),sq_nonneg w,hw,hn]
  by_contra! h
  have mono := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (2921/100000)*(w+29*n/100)-373/10 by linarith only [lo,h])
  nlinarith only [b,mono,mul_le_mul_of_nonneg_right lo hn,lo]

private theorem width {n l w : ℝ} (lo : 13000 ≤ n) (hw : 0 ≤ w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (27/2)*n+(471/10)*l+(1033/100)*w+872) :
    w < n/4 := by
  have hn : 0 ≤ n := by linarith only [lo]
  have b : (2921/100000)*w^2 ≤ (373/10)*w+(27/2)*n+1260 := by
    nlinarith only [p,sq_nonneg (2*(114959/80000)*l-(329/200)*w-471/10),sq_nonneg w,hw,hn]
  by_contra! h
  have mono := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (2921/100000)*(w+n/4)-373/10 by linarith only [lo,h])
  nlinarith only [b,mono,mul_le_mul_of_nonneg_right lo hn,lo]

private theorem later {n l w : ℝ} (lo : 13000 ≤ n) (hl : 0 ≤ l)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (27/2)*n+(471/10)*l+(1033/100)*w+872) :
    l < 4*n/25 := by
  have hn : 0 ≤ n := by linarith only [lo]
  have b : (3359/40000)*l^2 ≤ (641/10)*l+(27/2)*n+934 := by
    nlinarith only [p,sq_nonneg (w-(329/200)*l-1033/100),sq_nonneg l,hl,hn]
  by_contra! h
  have mono := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (3359/40000)*(l+4*n/25)-641/10 by linarith only [lo,h])
  nlinarith only [b,mono,mul_le_mul_of_nonneg_right lo hn,lo]

/-- The first projection locates the actual left endpoint below 4096, so the
second projection uses a smaller logarithmic coefficient on the same family. -/
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 13000 ≤ N) (hi : N < 13906) (g : Start N c L R F P T) :
    ((L : ℝ) < N/6 ∧ (L : ℝ)+((N : ℝ)-R) < N/4) ∧
      ∀ S∈F, (c:ℤ)∉S → 5*N<8*S.card := by
  have raw := FringeAxes.profile (by omega) (by omega) g
  have om := RootAvoiderCount20258.actual_omitted (by omega : 9000 ≤ N) (by omega : N < 2^16)
    g.root_mem g.legal g.near_card g.root
  have omR : ((TerminalDeficit51.OmittedAvoiders N 12 F (c : ℤ)).card : ℝ) ≤ 8*N := by exact_mod_cast om
  let w := (L : ℝ)+((N : ℝ)-R)
  have hw : 0 ≤ w := add_nonneg (Nat.cast_nonneg L) (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1 ≤ L := by have := g.root_left; omega
  have ln := g.left_right.trans g.right_ground
  have nlo : (13000 : ℝ) ≤ N := by exact_mod_cast lo
  have hN : Harmonic N ≤ 1033/100 := (HarmonicSharp39.actual_harmonic_tight N 14 (by omega)).trans (by norm_num)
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
  have size : 100*L<19*N := by exact_mod_cast (show 100*(L:ℝ)<19*N by linarith only [crude])
  have c12 : coefficient L ≤ 461/10 := (coefficient_at pos (show L < 2^12 by omega)).trans (by norm_num)
  have le := left (w:=w) nlo (Nat.cast_nonneg (α:=ℝ) L) (by linarith only [price (461/10) 8 c12 omR])
  have w0 := broad (l:=L) nlo hw (by linarith only [price (461/10) 8 c12 omR])
  have density := DivisorDensity.actual_density lo (by omega) g le.le w0.le
  let D := Omitted N c F
  have sub : D⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have law : Legal (Ground N) D := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have few := FringeWindow.dense_crooked (by omega) (by omega) law
    (fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1)
    (fun S hs => (density S (sub hs) (Finset.mem_filter.mp hs).2).1)
  have e : 6*(D.card:ℝ)≤5*N := by exact_mod_cast (show 6*D.card≤5*N by omega)
  have lower := price (461/10) (21/25) c12
    (show (D.card:ℝ)≤(21/25)*N by linarith only [e,nlo])
  have sharp := later (w:=w) nlo (Nat.cast_nonneg (α:=ℝ) L) (by linarith only [lower])
  have short := width (l:=L) nlo hw (by linarith only [lower])
  exact ⟨⟨by linarith only [sharp,nlo],short⟩,fun S hs miss => (density S hs miss).2 sharp.le⟩

#print axioms actual
end
end JSP233.DivisorAxes

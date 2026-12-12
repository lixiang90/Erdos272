module

public import Erdos272.Retention.N20258.RootDimensions20258
public import Erdos272.Resources.N291012.RootModel291012

@[expose] public section
namespace JSP233.LowerAxes
open StarCompletion HarmonicAbel29 DyadicWidth20258 RootModel291012
noncomputable section
set_option autoImplicit false

private theorem coefficient_at {L j : ℕ} (pos : 1 ≤ L) (cut : L < 2^j) :
    coefficient L ≤ 102/25+2*(53/100+(7/10)*(j : ℝ))+
      ((7/10)*(j : ℝ))^2/4+(7/10)*((7/10)*(j : ℝ))+3/5 := by
  have one : (1 : ℝ) ≤ L := by exact_mod_cast pos
  have pow : (L : ℝ) ≤ (2 : ℝ)^j := by exact_mod_cast cut.le
  have lg := Real.log_le_log (by linarith only [one] : (0 : ℝ)<L) pow
  rw [Real.log_pow] at lg
  have two : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have h : Real.log L ≤ (7/10)*(j : ℝ) := by
    simpa only [mul_comm (7/10 : ℝ)] using lg.trans (mul_le_mul_of_nonneg_left two (Nat.cast_nonneg j))
  have hs := pow_le_pow_left₀ (Real.log_nonneg one) h 2
  unfold coefficient
  linarith only [h,hs,HarmonicSharp39.actual_harmonic_tight L j cut]

private theorem left {n l w : ℝ} (lo : 18000 ≤ n) (hl : 0 ≤ l)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (584/25)*n+62*l+(1103/100)*w+872) :
    l < n/6 := by
  have hn : 0 ≤ n := by linarith only [lo]
  have b : (83/1000)*l^2 ≤ 81*l+24*n+934 := by
    nlinarith only [p,sq_nonneg (w-(329/200)*l-1103/100),sq_nonneg l,hl,hn]
  by_contra! h
  have mono := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (83/1000)*(l+n/6)-81 by linarith only [lo,h])
  nlinarith only [b,mono,mul_le_mul_of_nonneg_right lo hn,lo]

private theorem width {n l w : ℝ} (lo : 18000 ≤ n) (hw : 0 ≤ w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2 ≤ (584/25)*n+(461/10)*l+(1103/100)*w+872) :
    w < n/4 := by
  have hn : 0 ≤ n := by linarith only [lo]
  have b : (2921/100000)*w^2 ≤ (3743/100)*w+(584/25)*n+1245 := by
    nlinarith only [p,sq_nonneg (2*(114959/80000)*l-(329/200)*w-461/10),sq_nonneg w,hw,hn]
  by_contra! h
  have mono := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (2921/100000)*(w+n/4)-3743/100 by linarith only [lo,h])
  nlinarith only [b,mono,mul_le_mul_of_nonneg_right lo hn,lo]

/-- The first projection locates the actual left endpoint below 4096, so the
second projection uses a smaller logarithmic coefficient on the same family. -/
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 18000 ≤ N) (hi : N < 19227) (g : Start N c L R F P T) :
    (L : ℝ) < N/6 ∧ (L : ℝ)+((N : ℝ)-R) < N/4 := by
  have raw := GenericRecovery291012.actual_original_raw_profile_local (by omega : 19 ≤ N)
    (by omega : N ≤ 720896) g.root_mem g.legal g.near_card g.root_left g.left_right
    g.right_ground g.root g.right_member g.right_avoids g.right_lower g.left_member
    g.left_avoids g.left_upper g.outside
  have om := RootAvoiderCount20258.actual_omitted (by omega : 9000 ≤ N) (by omega : N < 2^16)
    g.root_mem g.legal g.near_card g.root
  have omR : ((TerminalDeficit51.OmittedAvoiders N 12 F (c : ℤ)).card : ℝ) ≤ 8*N := by exact_mod_cast om
  let w := (L : ℝ)+((N : ℝ)-R)
  have hw : 0 ≤ w := add_nonneg (Nat.cast_nonneg L) (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1 ≤ L := by have := g.root_left; omega
  have ln := g.left_right.trans g.right_ground
  have nlo : (18000 : ℝ) ≤ N := by exact_mod_cast lo
  have hN : Harmonic N ≤ 1103/100 := (HarmonicSharp39.actual_harmonic_tight N 15 (by omega)).trans (by norm_num)
  have price (k : ℝ) (hc : coefficient L ≤ k) :
      (114959/80000)*(L : ℝ)^2-(329/200)*L*w+w^2/2 ≤ (584/25)*N+k*L+(1103/100)*w+872 := by
    have ck := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) L)
    dsimp only [coefficient] at ck
    dsimp only [w] at *
    dsimp only [Recovery208.WidthProfile, CovarianceFamily214.MiddleCost, LocalRecovery208.GeometryCost,
      CovarianceScalar213.Polynomial, RootModel291012.Width] at raw
    nlinarith only [raw,omR,ck,mul_le_mul_of_nonneg_right hN hw,
      mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α := ℝ) N)]
  have c15 : coefficient L ≤ 62 := (coefficient_at pos (show L < 2^15 by omega)).trans (by norm_num)
  have le := left nlo (Nat.cast_nonneg (α := ℝ) L) (price 62 c15)
  have six : 6*L < N := by exact_mod_cast (show 6*(L : ℝ) < N by linarith only [le])
  have c12 : coefficient L ≤ 461/10 := (coefficient_at pos (show L < 2^12 by omega)).trans (by norm_num)
  exact ⟨le,width nlo hw (price (461/10) c12)⟩

#print axioms actual
end
end JSP233.LowerAxes

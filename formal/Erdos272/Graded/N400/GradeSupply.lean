module

public import Erdos272.Arithmetic.N712.GapCoreSquare

@[expose] public section
namespace JSP233.GradeSupply
open ShortSupplyProfile20258 FringeSupplyProfile
noncomputable section
set_option autoImplicit false

/-- A square certificate for a quadratic with the mixed term `-k*L*b`. -/
private theorem quadratic_bound {a L b k u v E : ℝ} (hD : 0 < 2*a-k^2)
    (hE : (u+k*v)^2+(2*a-k^2)*v^2 ≤ 2*(2*a-k^2)*E) :
    -E ≤ a*L^2-k*L*b+b^2/2-u*L-v*b := by
  have h : 0 ≤ 2*(2*a-k^2)*(a*L^2-k*L*b+b^2/2-u*L-v*b+E) := by
    calc
      0 ≤ ((2*a-k^2)*L-(u+k*v))^2 +
          (2*a-k^2)*(b-k*L-v)^2 +
          (2*(2*a-k^2)*E-((u+k*v)^2+(2*a-k^2)*v^2)) :=
        add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hD.le (sq_nonneg _))) (sub_nonneg.mpr hE)
      _ = _ := by ring
  have hh := nonneg_of_mul_nonneg_right h (show 0 < 2*(2*a-k^2) by linarith only [hD])
  linarith only [hh]

/-- Use the interval constraint c+b ≤ 0.421 n with a nonnegative
multiplier. The quadratic is affine in c, so it suffices to test 1 and l. -/
private theorem linear {n l b c : ℝ} (lo : 697≤n) (cp : 1≤c) (cl : c≤l)
    (short : c+b≤(421/1000)*n)
    (hp : alpha*l^2+(164/1000)*l*(l-c)-kappa*c*b+b^2/2 ≤
      (750/100)*n+(615/100)*l-b/2-(558/100)*c+145)
    (x y z t f s : ℝ) (ok : let v := -1/2+t*y-f
      let u := 615/100+t*x
      let d := u-558/100+t*z-f
      let e := 697*(t-750/100-(421/1000)*f)-145+t*s
      0≤f ∧ 750/100+(421/1000)*f≤t ∧
      (u+164/1000)^2+2*(alpha+164/1000)*(v+kappa)^2≤4*(alpha+164/1000)*(e+558/100+f-t*z) ∧
      (d+kappa*v)^2+(2*alpha-kappa^2)*v^2≤2*(2*alpha-kappa^2)*e) :
    x*l+y*b+z*c≤n+s := by
  obtain ⟨hf,ht,h0,h1⟩ := ok
  have atOne := quadratic_bound (L:=l) (b:=b) (a:=alpha+164/1000) (k:=0)
    (u:=615/100+t*x+164/1000) (v:=-1/2+t*y-f+kappa) (E:=697*(t-750/100-(421/1000)*f)-145+t*s+558/100+f-t*z)
    (by norm_num [alpha]) (by linarith only [h0])
  have atLeft := quadratic_bound (L:=l) (b:=b) (a:=alpha) (k:=kappa)
    (u:=615/100+t*x-558/100+t*z-f) (v:=-1/2+t*y-f) (E:=697*(t-750/100-(421/1000)*f)-145+t*s)
    (by norm_num [alpha,kappa]) h1
  have slack := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr ht)
  have paid := mul_le_mul_of_nonneg_left short hf
  apply le_of_mul_le_mul_left _ (show 0<t by linarith only [ht,hf])
  by_cases h : 0≤558/100+f-(164/1000)*l-kappa*b-t*z
  · linarith only [hp,atOne,slack,paid,mul_nonneg (sub_nonneg.mpr cp) h]
  · linarith only [hp,atLeft,slack,paid,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr cl) (le_of_not_ge h)]

theorem of_profile {N c L R m : ℕ} (lo : 697≤N) (pos : 1≤c) (hc : c<L) (rn : R≤N)
    (short : 1000*(c+(N-R))≤421*N) (count : (m:ℝ)≤1*N)
    (hp : GapCoreSquare.Gate N L ((N:ℝ)-R) c 0 0 0 m) :
    1000*L≤320*N ∧ 3*L+2*(L+(N-R))≤2*N ∧ 6*L+(N-R)≤N+5*c ∧ 3*(N-R)+c≤N := by
  have nlo : (697:ℝ)≤N := by exact_mod_cast lo
  have cl : (c:ℝ)≤L := by exact_mod_cast hc.le
  have room : (c:ℝ)+((N-R:ℕ):ℝ)≤(421/1000)*N := by
    have h : 1000*((c:ℝ)+((N-R:ℕ):ℝ))≤421*N := by exact_mod_cast short
    linarith only [h]
  have broad := linear nlo (by exact_mod_cast pos : (1:ℝ)≤c) cl room (by
    rw [Nat.cast_sub rn]
    norm_num [GapCoreSquare.Gate,GapCoreSquare.X,GapCoreSquare.Y,GapCoreSquare.V,GapCoreSquare.cost,GapCoreSquare.rate,GapCoreSquare.slope,ChainHead.factor,FlankDivisor.gain,ReachExterior.tax,Dual1310Window.loss] at hp
    unfold alpha kappa
    linarith only [hp,count])
  have bound : (25/8)*(L:ℝ)≤N ∧ (5/2)*(L:ℝ)+((N-R:ℕ):ℝ)≤N ∧
      6*(L:ℝ)+((N-R:ℕ):ℝ)≤N+5*c+1/2 ∧ 3*((N-R:ℕ):ℝ)+c≤N := by
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [broad (25/8) 0 0 33 35 0 (by norm_num [alpha,kappa])]
    · linarith only [broad (5/2) 1 0 50 62 0 (by norm_num [alpha,kappa])]
    · linarith only [broad 6 1 (-5) (82/5) 0 (1/2) (by norm_num [alpha,kappa])]
    · linarith only [broad 0 3 1 120 204 0 (by norm_num [alpha,kappa])]
  obtain ⟨left,width,gap,reach⟩ := bound
  have narrow : 5*L+2*(N-R)≤2*N := by
    exact_mod_cast (show (5:ℝ)*L+2*((N-R:ℕ):ℝ)≤2*N by linarith only [width])
  exact ⟨by exact_mod_cast (show 1000*(L:ℝ)≤320*N by linarith only [left]),by omega,
    by
      have strict : 6*L+(N-R)<N+5*c+1 := by
        exact_mod_cast (show (6:ℝ)*L+((N-R:ℕ):ℝ)<N+5*c+1 by linarith only [gap])
      omega,
    by exact_mod_cast (show 3*((N-R:ℕ):ℝ)+c≤N by linarith only [reach])⟩

end
end JSP233.GradeSupply

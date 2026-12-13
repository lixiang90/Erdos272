module

public import Erdos272.Retention.N1050.CrowdedProfile

@[expose] public section
namespace JSP233.CrowdedSupply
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

/-- The L-c term improves the endpoint c=0. Interpolation gives
both resource inequalities, with different supporting slopes. -/
private theorem linear {n l b c D : ℝ} (lo : 1050≤n) (cp : 0≤c) (cl : c≤l)
    (hp : alpha*l^2+((3/20))*l*(l-c)-kappa*c*b+b^2/2 ≤
      (1571/200)*n+((1611/100))*l-(229/200)*b-(1302/100)*c+D)
    (x y z t : ℝ) (ok : let v := -229/200+t*y
      let u := (1611/100)+t*x
      let d := u-1302/100+t*z
      let e := 1050*(t-1571/200)-D+t*z
      1571/200≤t ∧ u^2+2*(alpha+(3/20))*v^2≤4*(alpha+(3/20))*e ∧
      (d+kappa*v)^2+(2*alpha-kappa^2)*v^2≤2*(2*alpha-kappa^2)*e) :
    x*l+y*b+z*c≤n+z := by
  obtain ⟨ht,h0,h1⟩ := ok
  have atZero := quadratic_bound (L:=l) (b:=b) (a:=alpha+(3/20)) (k:=0)
    (u:=(1611/100)+t*x) (v:=-229/200+t*y) (E:=1050*(t-1571/200)-D+t*z)
    (by norm_num [alpha]) (by linarith only [h0])
  have atLeft := quadratic_bound (L:=l) (b:=b) (a:=alpha) (k:=kappa)
    (u:=(1611/100)+t*x-1302/100+t*z) (v:=-229/200+t*y) (E:=1050*(t-1571/200)-D+t*z)
    (by norm_num [alpha,kappa]) h1
  have slack := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr ht)
  apply le_of_mul_le_mul_left _ (show 0<t by linarith only [ht])
  by_cases h : 0≤1302/100-((3/20))*l-kappa*b-t*z
  · linarith only [hp,atZero,slack,mul_nonneg cp h]
  · linarith only [hp,atLeft,slack,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr cl) (le_of_not_ge h)]

/-- Centre the interpolation at c+1. The distance of at least one step to L
pays for a full extra mixed term. Only the outer phase needs a fixed fee. -/
theorem of_profile {N c L R m : ℕ} (lo : 1050≤N) (hc : c<L) (rn : R≤N)
    (count : 200*m≤189*N)
    (hp : CrowdedProfile.Gates N c L R (653/100) (-1-66/100+360/100-653/100-265/100) m) :
    1000*L≤320*N ∧ 3*L+2*(L+(N-R))≤2*N ∧ 6*L+(N-R)≤N+5*c ∧ 3*(N-R)+c≤N := by
  have nlo : (1050:ℝ)≤N := by exact_mod_cast lo
  have cl : (c:ℝ)+1≤L := by exact_mod_cast hc
  have cp : 0≤(c:ℝ)+1 := by positivity
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have ln := Nat.cast_nonneg (α:=ℝ) L
  have e : 200*(m:ℝ)≤189*N := by exact_mod_cast count
  have broad := linear (b:=((N-R:ℕ):ℝ)) (D:=98) nlo cp cl (by
    rw [Nat.cast_sub rn]
    dsimp only [CrowdedProfile.Gates,RootModel291012.Width,kappa] at hp ⊢
    linarith only [hp,e,nn,ln,Nat.cast_nonneg (α:=ℝ) c])
  have gap := broad 6 1 (-5) (225/10) (by norm_num [alpha,kappa])
  have left := broad (25/8) 0 0 (173/10) (by norm_num [alpha,kappa])
  have width := broad (5/2) 1 0 (173/10) (by norm_num [alpha,kappa])
  have reach := broad 0 3 1 (173/10) (by norm_num [alpha,kappa])
  have narrow : 5*L+2*(N-R)≤2*N := by
    exact_mod_cast (show (5:ℝ)*L+2*((N-R:ℕ):ℝ)≤2*N by linarith only [width])
  exact ⟨by exact_mod_cast (show 1000*(L:ℝ)≤320*N by linarith only [left]),by omega,
    by exact_mod_cast (show (6:ℝ)*L+((N-R:ℕ):ℝ)≤N+5*c by linarith only [gap]),
    by exact_mod_cast (show 3*((N-R:ℕ):ℝ)+c≤N by linarith only [reach])⟩

#print axioms of_profile
end
end JSP233.CrowdedSupply

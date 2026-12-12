module

public import Erdos272.Retention.N4500.PrimitiveSupply

@[expose] public section
namespace JSP233.FocalSupply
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
private theorem linear {n l b c : ℝ} (lo : 1700≤n) (cp : 0≤c) (cl : c≤l)
    (hp : alpha*l^2+(1/25)*l*(l-c)-kappa*c*b+b^2/2 ≤
      (988/100)*n+(2579/100)*l-b-(1261/100)*c+452)
    (x y z t : ℝ) (ok : let v := -1+t*y
      let u := 2579/100+t*x
      let d := u-1261/100+t*z
      let e := 1700*(t-988/100)-452
      988/100≤t ∧ u^2+2*(alpha+1/25)*v^2≤4*(alpha+1/25)*e ∧
      (d+kappa*v)^2+(2*alpha-kappa^2)*v^2≤2*(2*alpha-kappa^2)*e) :
    x*l+y*b+z*c≤n := by
  obtain ⟨ht,h0,h1⟩ := ok
  have atZero := quadratic_bound (L:=l) (b:=b) (a:=alpha+1/25) (k:=0)
    (u:=2579/100+t*x) (v:=-1+t*y) (E:=1700*(t-988/100)-452)
    (by norm_num [alpha]) (by linarith only [h0])
  have atLeft := quadratic_bound (L:=l) (b:=b) (a:=alpha) (k:=kappa)
    (u:=2579/100+t*x-1261/100+t*z) (v:=-1+t*y) (E:=1700*(t-988/100)-452)
    (by norm_num [alpha,kappa]) h1
  have slack := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr ht)
  apply le_of_mul_le_mul_left _ (show 0<t by linarith only [ht])
  by_cases h : 0≤1261/100-(1/25)*l-kappa*b-t*z
  · linarith only [hp,atZero,slack,mul_nonneg cp h]
  · linarith only [hp,atLeft,slack,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr cl) (le_of_not_ge h)]

theorem of_profile {N c L b : ℕ} (lo : 1700≤N) (hc : c≤L)
    (hp : alpha*(L:ℝ)^2+(1/25)*L*((L:ℝ)-c)-kappa*c*b+(b:ℝ)^2/2 ≤
      (988/100)*N+(2579/100)*L-b-(1261/100)*c+452) :
    6*L+b≤N+5*c ∧ 3*b+c≤N := by
  have h := linear (n:=N) (l:=L) (b:=b) (by exact_mod_cast lo) (Nat.cast_nonneg c) (by exact_mod_cast hc) hp
  have gap := h 6 1 (-5) 29 (by norm_num [alpha,kappa])
  have cap := h 0 3 1 25 (by norm_num [alpha,kappa])
  exact ⟨by exact_mod_cast (show (6:ℝ)*L+b≤N+5*c by linarith only [gap]),
    by exact_mod_cast (show (3:ℝ)*b+c≤N by linarith only [cap])⟩

#print axioms of_profile
end
end JSP233.FocalSupply

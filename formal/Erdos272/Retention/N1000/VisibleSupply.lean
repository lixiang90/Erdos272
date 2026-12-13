module

public import Erdos272.Retention.N1000.VisibleProfile

@[expose] public section
namespace JSP233.VisibleSupply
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
private theorem linear {n l b c D C U V g : ℝ} (lo : 1000≤n) (cp : 0≤c) (cl : c≤l)
    (hp : alpha*l^2+((164/1000))*l*(l-c)-kappa*c*b+b^2/2 ≤
      (1563/200)*n+((U))*l-(V)*b-(C)*c+D)
    (x y z t : ℝ) (ok : let v := -V+t*y
      let u := (U)+t*x
      let d := u-C+t*z
      let e := 1000*(t-1563/200)-D+t*g*z
      1563/200≤t ∧ u^2+2*(alpha+(164/1000))*v^2≤4*(alpha+(164/1000))*e ∧
      (d+kappa*v)^2+(2*alpha-kappa^2)*v^2≤2*(2*alpha-kappa^2)*e) :
    x*l+y*b+z*c≤n+g*z := by
  obtain ⟨ht,h0,h1⟩ := ok
  have atZero := quadratic_bound (L:=l) (b:=b) (a:=alpha+(164/1000)) (k:=0)
    (u:=(U)+t*x) (v:=-V+t*y) (E:=1000*(t-1563/200)-D+t*g*z)
    (by norm_num [alpha]) (by linarith only [h0])
  have atLeft := quadratic_bound (L:=l) (b:=b) (a:=alpha) (k:=kappa)
    (u:=(U)+t*x-C+t*z) (v:=-V+t*y) (E:=1000*(t-1563/200)-D+t*g*z)
    (by norm_num [alpha,kappa]) h1
  have slack := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr ht)
  apply le_of_mul_le_mul_left _ (show 0<t by linarith only [ht])
  by_cases h : 0≤C-((164/1000))*l-kappa*b-t*z
  · linarith only [hp,atZero,slack,mul_nonneg cp h]
  · linarith only [hp,atLeft,slack,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr cl) (le_of_not_ge h)]

/-- Shift by one for adjacent endpoints and two otherwise. In the
adjacent case the absence of nonunit classes funds the shorter shift. -/
theorem of_profile {N c L R m : ℕ} (lo : 1000≤N) (hc : c<L) (rn : R≤N)
    (count : 200*m≤189*N)
    (hp : VisibleProfile.Gates N c L R (649/100) (-1-63/100+360/100-649/100-265/100)
      (m-(129/200)*((N:ℝ)-R)-VisibleProfile.bonus c L)) :
    1000*L≤320*N ∧ 3*L+2*(L+(N-R))≤2*N ∧ 6*L+(N-R)≤N+5*c ∧ 3*(N-R)+c≤N := by
  have nlo : (1000:ℝ)≤N := by exact_mod_cast lo
  have e : 200*(m:ℝ)≤189*N := by exact_mod_cast count
  have bound : (25/8)*(L:ℝ)≤N ∧ (5/2)*(L:ℝ)+((N-R:ℕ):ℝ)≤N ∧
      6*(L:ℝ)+((N-R:ℕ):ℝ)≤N+5*c ∧ 3*((N-R:ℕ):ℝ)+c≤N := by
    dsimp only [VisibleProfile.Gates,RootModel291012.Width,VisibleProfile.bonus] at hp
    by_cases adj : L=c+1
    · rw [ite_eq_left adj] at hp
      have cl : (c:ℝ)+1≤L := by exact_mod_cast (show c+1≤L by omega)
      have cp : 0≤(c:ℝ)+1 := by positivity
      have broad := linear (b:=((N-R:ℕ):ℝ)) (D:=106) (g:=1) (U:=14556/1000)
        (C:=1203/100) (V:=1790/1000) nlo cp cl (by
          rw [Nat.cast_sub rn]
          unfold kappa at hp ⊢
          linarith only [hp,e,Nat.cast_nonneg (α:=ℝ) c])
      refine ⟨?_,?_,?_,?_⟩
      · linarith only [broad (25/8) 0 0 (163/10) (by norm_num [alpha,kappa])]
      · linarith only [broad (5/2) 1 0 (163/10) (by norm_num [alpha,kappa])]
      · linarith only [broad 6 1 (-5) (222/10) (by norm_num [alpha,kappa])]
      · linarith only [broad 0 3 1 (163/10) (by norm_num [alpha,kappa])]
    · rw [ite_eq_right adj] at hp
      have cl : (c:ℝ)+2≤L := by exact_mod_cast (show c+2≤L by omega)
      have cp : 0≤(c:ℝ)+2 := by positivity
      have broad := linear (b:=((N-R:ℕ):ℝ)) (D:=106) (g:=2) (U:=14392/1000)
        (C:=1145/100) (V:=2435/1000) nlo cp cl (by
          rw [Nat.cast_sub rn]
          unfold kappa at hp ⊢
          linarith only [hp,e,Nat.cast_nonneg (α:=ℝ) c])
      refine ⟨?_,?_,?_,?_⟩
      · linarith only [broad (25/8) 0 0 (163/10) (by norm_num [alpha,kappa])]
      · linarith only [broad (5/2) 1 0 (163/10) (by norm_num [alpha,kappa])]
      · linarith only [broad 6 1 (-5) (222/10) (by norm_num [alpha,kappa])]
      · linarith only [broad 0 3 1 (163/10) (by norm_num [alpha,kappa])]
  obtain ⟨left,width,gap,reach⟩ := bound
  have narrow : 5*L+2*(N-R)≤2*N := by
    exact_mod_cast (show (5:ℝ)*L+2*((N-R:ℕ):ℝ)≤2*N by linarith only [width])
  exact ⟨by exact_mod_cast (show 1000*(L:ℝ)≤320*N by linarith only [left]),by omega,
    by exact_mod_cast (show (6:ℝ)*L+((N-R:ℕ):ℝ)≤N+5*c by linarith only [gap]),
    by exact_mod_cast (show 3*((N-R:ℕ):ℝ)+c≤N by linarith only [reach])⟩

#print axioms of_profile
end
end JSP233.VisibleSupply

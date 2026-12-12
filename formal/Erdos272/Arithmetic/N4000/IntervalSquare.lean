module

public import Erdos272.Retention.N5600.GridProfile

@[expose] public section
namespace JSP233.IntervalSquare
noncomputable section
set_option autoImplicit false

/-- A common form for the three remaining step cutoffs. -/
def Gate (n l b c z e : ℝ) : Prop :=
  (23359/80000)*l^2-z*l*b-(129/200-z)*c*b+b^2/2 ≤
    (21/2)*n+(419/10)*l-6*c+884+e

def OK (w k u v r : ℝ) : Prop :=
  let d := (23359/40000)*w^2-k^2
  0<d ∧ w*u^2+2*k*u*v+(23359/40000)*w*v^2≤2*d*r

def Fits (z e w h : ℝ) : Prop :=
  let r := 4000*(h-w*(21/2+e))-884*w-66
  0<w ∧ w*(21/2+e)≤h ∧
  OK w (z*w+6*(1+z)) (419/10*w+24) 24 r ∧
  OK w (129/200*w+6*z) ((419/10-6)*w+519) 24 r

private theorem square {w k u v r : ℝ} (pos : 0<w) (test : OK w k u v r) (l b : ℝ) :
    -r≤w*((23359/80000)*l^2+b^2/2)-k*l*b-u*l-v*b := by
  let d := (23359/40000)*w^2-k^2
  obtain ⟨hd,fee⟩ := test
  change 0<d at hd
  have hn : 0≤2*w*d*(w*((23359/80000)*l^2+b^2/2)-k*l*b-u*l-v*b+r) := by
    calc
      0 ≤ (d*l-(w*u+k*v))^2 + d*(w*b-k*l-v)^2 +
          w*(2*d*r-(w*u^2+2*k*u*v+(23359/40000)*w*v^2)) :=
        add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _)))
          (mul_nonneg pos.le (sub_nonneg.mpr fee))
      _ = _ := by unfold d; ring
  have := nonneg_of_mul_nonneg_right hn (by positivity : 0<2*w*d)
  linarith only [this]

/-- The residual after subtracting the progression count from a multiple of
the gate is affine in c. Both endpoints of the segment 0 ≤ c ≤ l are checked. -/
theorem charge {n l b c z e w h q m : ℝ} (lo : 4000≤n) (cp : 0≤c) (cl : c≤l)
    (gate : Gate n l b c z m) (less : m≤e*n) (fee : q≤(1+z)*l*b-c*b+4*(l+b)+11)
    (fit : Fits z e w h) : 6*q+495*c≤h*n := by
  obtain ⟨pos,cost,a,d⟩ := fit
  have atZero := square pos a l b
  have atLeft := square pos d l b
  have price := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr cost)
  have pay := mul_le_mul_of_nonneg_left gate pos.le
  have cap := mul_le_mul_of_nonneg_left less pos.le
  by_cases sign : 0≤6*b-495+w*(6-(129/200-z)*b)
  · linarith only [atZero,price,pay,cap,fee,mul_nonneg cp sign]
  · linarith only [atLeft,price,pay,cap,fee,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr cl) (le_of_not_ge sign)]

theorem four : Fits (61/144) (81/10) 29 775 := by norm_num [Fits,OK]
theorem three : Fits (13/36) 8 25 680 := by norm_num [Fits,OK]
theorem two : Fits (1/4) 5 19 462 := by norm_num [Fits,OK]
theorem twoAgain : Fits (1/4) 3 (97/5) 424 := by norm_num [Fits,OK]
theorem one : Fits 0 3 (81/10) 175 := by norm_num [Fits,OK]

#print axioms charge
end
end JSP233.IntervalSquare

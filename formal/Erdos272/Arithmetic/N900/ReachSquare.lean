module

public import Erdos272.Arithmetic.N900.ReachDivisor
public import Erdos272.Retention.N900.ReachExterior
public import Erdos272.Retention.N1050.CrowdedFee

@[expose] public section
namespace JSP233.ReachSquare
noncomputable section
set_option autoImplicit false

open ReachDivisor (gain)
open CrowdedFee (left right)

def Gate (n l b c z p i e : ℝ) : Prop :=
  (23359/80000)*l^2+(164/1000)*l*(l-c)-z*l*b-(129/200-z-p-i)*c*b+b^2/2 ≤
    (687/100)*n+(1605/100)*l-((1028/100+gain z-ReachExterior.tax p i))*c+b/2+85+e

def OK (w j k u v r : ℝ) : Prop :=
  let a := (23359/40000)*w-2*j
  let d := a*w-k^2
  0<d ∧ w*u^2+2*k*u*v+a*v^2≤2*d*r

def Endpoint (y0 z p i r w f g j t y : ℝ) : Prop :=
  OK w (j*t^2-(164/1000)*w*(1-t)) ((z+t*(129/200-z-p-i))*w+f*(1+z-y0-t*(1+r/4)))
    ((1605/100-(1028/100+gain z-ReachExterior.tax p i)*t)*w+g*t-f*t+left z*f) (right z*f+w/2) y

def Fits (y0 z p i r e w h f g j a d : ℝ) : Prop :=
  let y := 900*(h-w*(687/100+e))-85*w-2*f
  0<w ∧ w*(687/100+e)≤h ∧ Endpoint y0 z p i r w f g j a y ∧ Endpoint y0 z p i r w f g j d y

private theorem square {w j k u v r : ℝ} (pos : 0<w) (test : OK w j k u v r) (l b : ℝ) :
    -r≤w*((23359/80000)*l^2+b^2/2)-j*l^2-k*l*b-u*l-v*b := by
  let a := (23359/40000)*w-2*j
  let d := a*w-k^2
  obtain ⟨hd,fee⟩ := test
  change 0<d at hd
  have hn : 0≤2*w*d*(w*((23359/80000)*l^2+b^2/2)-j*l^2-k*l*b-u*l-v*b+r) := by
    calc
      0 ≤ (d*l-(w*u+k*v))^2 + d*(w*b-k*l-v)^2 +
          w*(2*d*r-(w*u^2+2*k*u*v+a*v^2)) :=
        add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))) (mul_nonneg pos.le (sub_nonneg.mpr fee))
      _ = _ := by unfold d a; ring
  have := nonneg_of_mul_nonneg_right hn (by positivity : 0<2*w*d)
  linarith only [this]

/-- Interpolate in the root c. The penalty involving c squared is convex,
so the two endpoint tests still suffice. -/
theorem charge {y0 n l b c z p i r e w h q m f g j a d : ℝ} (lo : 900≤n) (ha : a*l≤c) (hd : c≤d*l)
    (gate : Gate n l b c z p i m) (less : m≤e*n)
    (fee : q+r*c*b/4≤(1+z-y0)*l*b-c*b+left z*l+right z*b-c+2)
    (fp : 0≤f) (jp : 0≤j) (fit : Fits y0 z p i r e w h f g j a d) : f*q+g*c+j*c^2≤h*n := by
  obtain ⟨pos,cost,left,right⟩ := fit
  have atZero := square pos left l b
  have atLeft := square pos right l b
  have price := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr cost)
  have pay := mul_le_mul_of_nonneg_left gate pos.le
  have cap := mul_le_mul_of_nonneg_left less pos.le
  have qfee := mul_le_mul_of_nonneg_left fee fp
  have chord := mul_nonneg jp (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd))
  by_cases sign : 0≤f*b+f*r*b/4-g+f-j*(a+d)*l+w*((1028/100+gain z-ReachExterior.tax p i)-(164/1000)*l-(129/200-z-p-i)*b)
  · linarith only [atZero,price,pay,cap,qfee,chord,mul_nonneg (sub_nonneg.mpr ha) sign]
  · linarith only [atLeft,price,pay,cap,qfee,chord,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) (le_of_not_ge sign)]


/-- At low c use the coefficient 7/2, at high c use 5.
Only the splitting point and the two square multipliers vary. -/
def Split (y z i r e h x w v : ℝ) : Prop :=
  Fits y z 0 i r e w (h-1330/100-(7/2)*e) (7/2) 31 (891/1000) 0 x ∧
  Fits y z 0 i r e v (h-1330/100-5*e) 5 41 (236/1000) x 1

def Odd (y z p i r e h w : ℝ) : Prop :=
  Fits y z p i r e w (h-1330/100-(7/2)*e) (7/2) (142/10) (669/1000) 0 1 ∨
  Fits y z p i r e w (h-1330/100-4*e) 4 (163/10) (487/1000) 0 1

def Wide (y z p i j e h : ℝ) : Prop :=
  (∃ x w v, Split y z 0 (1+4/9) e h x w v) ∧
  (∃ x w v, Split y z i 1 e h x w v) ∧
  (∃ w, Odd y z p 0 (4/9) e h w) ∧
  (∃ w, Odd y z p j 0 e h w)

#print axioms charge
end
end JSP233.ReachSquare

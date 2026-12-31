module

public import Erdos272.Arithmetic.N712.GapCoreSquare

@[expose] public section
namespace JSP233.GradeSquare
noncomputable section
set_option autoImplicit false

open FlankDivisor (gain)
open ChainHead (left right factor)
open GapCoreSquare (border OK edge V fixed)

def X (z : ℝ) := 865/100+factor z
def Y (z p i : ℝ) := 723/100+gain z-ReachExterior.tax p i

/-- Keep the first prefix saving uniformly. No right endpoint rebate is needed. -/
def Gate (n l b c z p i e : ℝ) : Prop :=
  (23359/80000)*l^2+(164/1000)*l*(l-c)-z*l*b-(129/200-z-p-i)*c*b+b^2/2 ≤
    (650/100)*n+X z*l-Y z p i*c+V z*b+85+e

/-- The divisor estimate saves an additional 12/10000 of the mixed term. -/
def Endpoint (z p i r w f g j t y : ℝ) : Prop :=
  OK w (j*t^2-(164/1000)*w*(1-t)) ((z+t*(6438/10000-z-p-i))*w+f*(1+z-t*(1+r/4)))
    ((X z-Y z p i*t)*w+g*t-f*t+left z*f+border z*(w+f)-3/2+t)
    (right z*f+w*V z+border z*(w+f)-1) y

def Fits (z p i r e w h f g j a d : ℝ) : Prop :=
  let y := 580*(h-w*(650/100+e))-85*w-2*f-fixed z*(w+f)
  0<w ∧ w*(650/100+e)≤h ∧ Endpoint z p i r w f g j a y ∧ Endpoint z p i r w f g j d y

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
theorem charge {n l b c z p i r e w h q m f g j a d : ℝ} (lo : 580≤n) (ha : a*l≤c) (hd : c≤d*l)
    (gate : Gate n l b c z p i (m+edge z l b-12/10000*c*b)) (less : m≤e*n)
    (fee : q-edge z l b+r*c*b/4≤(1+z)*l*b-c*b+left z*l+right z*b-c+2)
    (fp : 0≤f) (jp : 0≤j) (fit : Fits z p i r e w h f g j a d) : f*q+g*c+j*c^2-3/2*l-b+c≤h*n := by
  obtain ⟨pos,limit,left,right⟩ := fit
  have atZero := square pos left l b
  have atLeft := square pos right l b
  have price := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr limit)
  have pay := mul_le_mul_of_nonneg_left gate pos.le
  have cap := mul_le_mul_of_nonneg_left less pos.le
  have qfee := mul_le_mul_of_nonneg_left fee fp
  unfold edge at pay qfee
  have chord := mul_nonneg jp (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd))
  by_cases sign : 0≤f*b+f*r*b/4-g-1+f-j*(a+d)*l+w*((Y z p i)-(164/1000)*l-(6438/10000-z-p-i)*b)
  · linarith only [atZero,price,pay,cap,qfee,chord,mul_nonneg (sub_nonneg.mpr ha) sign]
  · linarith only [atLeft,price,pay,cap,qfee,chord,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) (le_of_not_ge sign)]

/-- At low c use the coefficient 17/5, at high c use 49/10.
Only the splitting point and the two square multipliers vary. -/
def Split (z i r e h x w v : ℝ) : Prop :=
  Fits z 0 i r e w (h-1375/100-(17/5)*e) (17/5) (-761/100) (1017/1000) 0 x ∧
  Fits z 0 i r e v (h-1400/100-(49/10)*e) (49/10) (252/100) (347/1000) x 1

def Odd (z p i r e h w : ℝ) : Prop :=
  Fits z p i r e w (h-1300/100-(7/2)*e) (7/2) (-749/100) (710/1000) 0 1 ∨
  Fits z p i r e w (h-1300/100-4*e) 4 (-550/100) (529/1000) 0 1

def Wide (z p i j e h : ℝ) : Prop :=
  (∃ x w v, Split z 0 (1+4/9) e h x w v) ∧
  (∃ x w v, Split z i 1 e h x w v) ∧
  (∃ w, Odd z p 0 (4/9) e h w) ∧
  (∃ w, Odd z p j 0 e h w)

end
end JSP233.GradeSquare

module

public import Erdos272.Retention.N1310.Dual1310Steps

@[expose] public section
namespace JSP233.DescentSquare
noncomputable section
set_option autoImplicit false

open ExclusiveSquare (rate rebate)

def Gate (n l b c z p e : ℝ) : Prop :=
  (23359/80000)*l^2+(3/20)*l*(l-c)-z*l*b-(129/200-z-p)*c*b+b^2/2 ≤
    (758/100)*n+(1634/100)*l-((671/100+rebate z-Dual1310Window.loss p))*c+83+e

def OK (w j k u v r : ℝ) : Prop :=
  let a := (23359/40000)*w-2*j
  let d := a*w-k^2
  0<d ∧ w*u^2+2*k*u*v+a*v^2≤2*d*r

def Endpoint (z p r w f g j t y : ℝ) : Prop :=
  OK w (j*t^2-(3/20)*w*(1-t)) ((z+t*(129/200-z-p))*w+f*(1+z-t*(1+r/4)))
    ((1634/100-(671/100+rebate z-Dual1310Window.loss p)*t)*w+g*t+rate z*f) (rate z*f) y

def Fits (z p r e w h f g j a d : ℝ) : Prop :=
  let y := 1200*(h-w*(758/100+e))-83*w-11*f
  0<w ∧ w*(758/100+e)≤h ∧ Endpoint z p r w f g j a y ∧ Endpoint z p r w f g j d y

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
theorem charge {n l b c z p r e w h q m f g j a d : ℝ} (lo : 1200≤n) (ha : a*l≤c) (hd : c≤d*l)
    (gate : Gate n l b c z p m) (less : m≤e*n)
    (fee : q+r*c*b/4≤(1+z)*l*b-c*b+rate z*(l+b)+11)
    (fp : 0≤f) (jp : 0≤j) (fit : Fits z p r e w h f g j a d) : f*q+g*c+j*c^2≤h*n := by
  obtain ⟨pos,cost,left,right⟩ := fit
  have atZero := square pos left l b
  have atLeft := square pos right l b
  have price := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr cost)
  have pay := mul_le_mul_of_nonneg_left gate pos.le
  have cap := mul_le_mul_of_nonneg_left less pos.le
  have qfee := mul_le_mul_of_nonneg_left fee fp
  have chord := mul_nonneg jp (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd))
  by_cases sign : 0≤f*b+f*r*b/4-g-j*(a+d)*l+w*((671/100+rebate z-Dual1310Window.loss p)-(3/20)*l-(129/200-z-p)*b)
  · linarith only [atZero,price,pay,cap,qfee,chord,mul_nonneg (sub_nonneg.mpr ha) sign]
  · linarith only [atLeft,price,pay,cap,qfee,chord,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) (le_of_not_ge sign)]

def Pair (z p e h x w v u : ℝ) : Prop :=
  Fits z 0 1 e w (h-67/5-4*e) 4 36 (13/20) 0 x ∧
  Fits z 0 1 e v (h-67/5-5*e) 5 42 (6/25) x 1 ∧
  Fits z p 0 e u (h-67/5-4*e) 4 18 (61/125) 0 1

def Intervals (z e h w v : ℝ) : Prop :=
  Fits z 0 0 e w (h-67/5-4*e) 4 36 (13/20) 0 (39/50) ∧
  Fits z 0 0 e v (h-67/5-(17/3)*e) (17/3) 46 0 (39/50) 1

theorem start : Pair (85758209/153679680) (19/500) (893/100) 432 (938/1000)
    (1905/100) (1838/100) (2047/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem six : Pair (61/144+1/25+1/36) (1/20) (841/100) 370 (9/10)
    (1609/100) (1565/100) (1751/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem four : Pair (61/144) (7/100) (808/100) 301 (17/20)
    (1304/100) (1294/100) (1410/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem three : Pair (13/36) (3/25) 8 244 (17/20)
    (1085/100) (1035/100) (1023/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem two : Pair (1/4) (3/25) (535/100) 157 (4/5)
    (762/100) (719/100) (804/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem again : Pair (1/4) (3/25) (282/100) 126 (4/5)
    (773/100) (731/100) (815/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem unit : Intervals 0 (238/100) 91 (555/100) (505/100) := by
  norm_num [Intervals,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

#print axioms charge
end
end JSP233.DescentSquare

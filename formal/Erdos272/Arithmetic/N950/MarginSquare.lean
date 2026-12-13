module

public import Erdos272.Arithmetic.N950.MarginDivisor
public import Erdos272.Retention.N1050.CrowdedFee

@[expose] public section
namespace JSP233.MarginSquare
noncomputable section
set_option autoImplicit false

open MarginDivisor (gain)
open CrowdedFee (left right)

def Gate (n l b c z p e : ℝ) : Prop :=
  (23359/80000)*l^2+(164/1000)*l*(l-c)-z*l*b-(129/200-z-p)*c*b+b^2/2 ≤
    (687/100)*n+(1605/100)*l-((1032/100+gain z-Dual1310Window.loss p))*c+b/2+85+e

def OK (w j k u v r : ℝ) : Prop :=
  let a := (23359/40000)*w-2*j
  let d := a*w-k^2
  0<d ∧ w*u^2+2*k*u*v+a*v^2≤2*d*r

def Endpoint (y0 z p r w f g j t y : ℝ) : Prop :=
  OK w (j*t^2-(164/1000)*w*(1-t)) ((z+t*(129/200-z-p))*w+f*(1+z-y0-t*(1+r/4)))
    ((1605/100-(1032/100+gain z-Dual1310Window.loss p)*t)*w+g*t-f*t+left z*f) (right z*f+w/2) y

def Fits (y0 z p r e w h f g j a d : ℝ) : Prop :=
  let y := 950*(h-w*(687/100+e))-85*w-2*f
  0<w ∧ w*(687/100+e)≤h ∧ Endpoint y0 z p r w f g j a y ∧ Endpoint y0 z p r w f g j d y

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
theorem charge {y0 n l b c z p r e w h q m f g j a d : ℝ} (lo : 950≤n) (ha : a*l≤c) (hd : c≤d*l)
    (gate : Gate n l b c z p m) (less : m≤e*n)
    (fee : q+r*c*b/4≤(1+z-y0)*l*b-c*b+left z*l+right z*b-c+2)
    (fp : 0≤f) (jp : 0≤j) (fit : Fits y0 z p r e w h f g j a d) : f*q+g*c+j*c^2≤h*n := by
  obtain ⟨pos,cost,left,right⟩ := fit
  have atZero := square pos left l b
  have atLeft := square pos right l b
  have price := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr cost)
  have pay := mul_le_mul_of_nonneg_left gate pos.le
  have cap := mul_le_mul_of_nonneg_left less pos.le
  have qfee := mul_le_mul_of_nonneg_left fee fp
  have chord := mul_nonneg jp (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd))
  by_cases sign : 0≤f*b+f*r*b/4-g+f-j*(a+d)*l+w*((1032/100+gain z-Dual1310Window.loss p)-(164/1000)*l-(129/200-z-p)*b)
  · linarith only [atZero,price,pay,cap,qfee,chord,mul_nonneg (sub_nonneg.mpr ha) sign]
  · linarith only [atLeft,price,pay,cap,qfee,chord,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) (le_of_not_ge sign)]

def Pair (y0 z p e h x w v u : ℝ) : Prop :=
  Fits y0 z 0 1 e w (h-1330/100-4*e) 4 36 (13/20) 0 x ∧
  Fits y0 z 0 1 e v (h-1330/100-5*e) 5 42 (6/25) x 1 ∧
  Fits y0 z p 0 e u (h-1330/100-4*e) 4 18 (61/125) 0 1

def Intervals (z e h w v : ℝ) : Prop :=
  Fits 0 z 0 0 e w (h-1330/100-4*e) 4 36 (13/20) 0 (39/50) ∧
  Fits 0 z 0 0 e v (h-1330/100-(17/3)*e) (17/3) 46 0 (39/50) 1

theorem start : Pair (0/1000) (85758209/153679680) (45/1000) (826/100) (35800/100) (93/100)
    (17928/1000) (17619/1000) (18815/1000) := by
  norm_num [Pair,Fits,Endpoint,OK,left,right,gain,Dual1310Window.loss]

theorem seven : Pair (46/1000) (85758209/153679680) (45/1000) (826/100) (34300/100) (82/100)
    (17004/1000) (16850/1000) (17331/1000) := by
  norm_num [Pair,Fits,Endpoint,OK,left,right,gain,Dual1310Window.loss]

theorem six : Pair (0/1000) (61/144+1/25+1/36) (7/100) (777/100) (29800/100) (90/100)
    (15275/1000) (14828/1000) (14805/1000) := by
  norm_num [Pair,Fits,Endpoint,OK,left,right,gain,Dual1310Window.loss]

theorem four : Pair (0/1000) (61/144) (7/100) (746/100) (25900/100) (88/100)
    (12707/1000) (12151/1000) (13515/1000) := by
  norm_num [Pair,Fits,Endpoint,OK,left,right,gain,Dual1310Window.loss]

theorem three : Pair (0/1000) (13/36) (3/25) (738/100) (21600/100) (85/100)
    (10472/1000) (10001/1000) (10091/1000) := by
  norm_num [Pair,Fits,Endpoint,OK,left,right,gain,Dual1310Window.loss]

theorem again : Pair (0/1000) (13/36) (3/25) (579/100) (20200/100) (85/100)
    (10539/1000) (10070/1000) (10147/1000) := by
  norm_num [Pair,Fits,Endpoint,OK,left,right,gain,Dual1310Window.loss]

theorem two : Pair (0/1000) (1/4) (3/25) (522/100) (14200/100) (78/100)
    (7819/1000) (7120/1000) (7819/1000) := by
  norm_num [Pair,Fits,Endpoint,OK,left,right,gain,Dual1310Window.loss]

theorem twice : Pair (0/1000) (1/4) (3/25) (296/100) (11460/100) (76/100)
    (7896/1000) (7368/1000) (7896/1000) := by
  norm_num [Pair,Fits,Endpoint,OK,left,right,gain,Dual1310Window.loss]

theorem unit : Intervals 0 (234/100) (8300/100) (5314/1000) (4799/1000) := by
  norm_num [Intervals,Fits,Endpoint,OK,left,right,gain,Dual1310Window.loss]

#print axioms charge
end
end JSP233.MarginSquare

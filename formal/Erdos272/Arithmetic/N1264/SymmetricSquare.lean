module

public import Erdos272.Retention.N1310.Dual1310Steps

@[expose] public section
namespace JSP233.SymmetricSquare
noncomputable section
set_option autoImplicit false

open ExclusiveSquare (rate rebate)

def Gate (n l b c z p e : ℝ) : Prop :=
  (23359/80000)*l^2+(3/25)*l*(l-c)-z*l*b-(129/200-z-p)*c*b+b^2/2 ≤
    (762/100)*n+(2034/100)*l-((1095/100+rebate z-Dual1310Window.loss p))*c+679+e

def OK (w j k u v r : ℝ) : Prop :=
  let a := (23359/40000)*w-2*j
  let d := a*w-k^2
  0<d ∧ w*u^2+2*k*u*v+a*v^2≤2*d*r

def Endpoint (z p r w f g j t y : ℝ) : Prop :=
  OK w (j*t^2-(3/25)*w*(1-t)) ((z+t*(129/200-z-p))*w+f*(1+z-t*(1+r/4)))
    ((2034/100-(1095/100+rebate z-Dual1310Window.loss p)*t)*w+g*t+rate z*f) (rate z*f) y

def Fits (z p r e w h f g j a d : ℝ) : Prop :=
  let y := 1264*(h-w*(762/100+e))-679*w-11*f
  0<w ∧ w*(762/100+e)≤h ∧ Endpoint z p r w f g j a y ∧ Endpoint z p r w f g j d y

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
theorem charge {n l b c z p r e w h q m f g j a d : ℝ} (lo : 1264≤n) (ha : a*l≤c) (hd : c≤d*l)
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
  by_cases sign : 0≤f*b+f*r*b/4-g-j*(a+d)*l+w*((1095/100+rebate z-Dual1310Window.loss p)-(3/25)*l-(129/200-z-p)*b)
  · linarith only [atZero,price,pay,cap,qfee,chord,mul_nonneg (sub_nonneg.mpr ha) sign]
  · linarith only [atLeft,price,pay,cap,qfee,chord,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) (le_of_not_ge sign)]

def Pair (z p e h x w v u : ℝ) : Prop :=
  Fits z 0 1 e w (h-15-4*e) 4 84 (327/500) 0 x ∧
  Fits z 0 1 e v (h-15-5*e) 5 102 (61/250) x 1 ∧
  Fits z p 0 e u (h-15-4*e) 4 46 (49/100) 0 1

def Intervals (z e h w v : ℝ) : Prop :=
  Fits z 0 0 e w (h-15-4*e) 4 84 (327/500) 0 (39/50) ∧
  Fits z 0 0 e v (h-15-(17/3)*e) (17/3) 115 0 (39/50) 1

theorem start : Pair (85758209/153679680) (19/500) (893/100) 451 (938/1000)
    (2017/100) (1927/100) (2064/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem six : Pair (61/144+1/25+1/36) (1/20) (841/100) 388 (9/10)
    (1696/100) (1659/100) (1769/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem four : Pair (61/144) (7/100) (808/100) 328 (17/20)
    (1389/100) (1386/100) (1428/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem three : Pair (13/36) (3/25) 8 273 (17/20)
    (1161/100) (1116/100) (1104/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem two : Pair (1/4) (3/25) (535/100) 176 (4/5)
    (825/100) (788/100) (825/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem again : Pair (1/4) (3/25) (282/100) 144 (4/5)
    (841/100) (805/100) (838/100) := by
  norm_num [Pair,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem unit : Intervals 0 (238/100) 108 (608/100) (565/100) := by
  norm_num [Intervals,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

theorem last : Intervals 0 1 93 (617/100) (575/100) := by
  norm_num [Intervals,Fits,Endpoint,OK,rate,rebate,Dual1310Window.loss]

#print axioms charge
end
end JSP233.SymmetricSquare

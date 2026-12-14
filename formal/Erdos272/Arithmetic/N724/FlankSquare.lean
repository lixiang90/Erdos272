module

public import Erdos272.Arithmetic.N724.FlankDivisor
public import Erdos272.Retention.N900.ReachExterior
public import Erdos272.Retention.N850.ChainEnd
public import Erdos272.Retention.N850.ChainHead

@[expose] public section
namespace JSP233.FlankSquare
noncomputable section
set_option autoImplicit false

open FlankDivisor (gain)
open ChainHead (left right factor)
def rate (p i : ℝ) : ℝ :=
  if p=0 then (if i=0 then 0 else 106/100) else (if i=0 then 180/100 else 245/100)
def slope (p i : ℝ) : ℝ := if p=0 ∧ i=0 then 5/2 else 0
def cost (p i : ℝ) : ℝ := if p=0 ∧ i=0 then 145 else 85
def X (z p i : ℝ) := 965/100-slope p i-(1-factor z)
def Y (z p i : ℝ) := 735/100+gain z-ReachExterior.tax p i-slope p i-rate p i
def V (z : ℝ) := 1/2-(1-factor z)

theorem refund (p i n l c : ℝ) :
    ChainEnd.eraseCost p i n l c=rate p i*(n-c)+slope p i*(l-c)+85-cost p i := by
  unfold ChainEnd.eraseCost rate slope cost
  split_ifs <;> first | tauto | ring

def Gate (n l b c z p i e : ℝ) : Prop :=
  (23359/80000)*l^2+(164/1000)*l*(l-c)-z*l*b-(129/200-z-p-i)*c*b+b^2/2 ≤
    (651/100-rate p i)*n+X z p i*l-Y z p i*c+V z*b+cost p i+e

def OK (w j k u v r : ℝ) : Prop :=
  let a := (23359/40000)*w-2*j
  let d := a*w-k^2
  0<d ∧ w*u^2+2*k*u*v+a*v^2≤2*d*r

/-- Retain the width dependence of the short-step boundary error in
both inequalities until after the square has been completed. -/
def border (z : ℝ) : ℝ :=
  if z=85758209/153679680 then 103/100 else if z=61/144+1/25+1/36 then 9/20
  else if z=61/144 then 1/12 else 0

def fixed (z : ℝ) : ℝ :=
  if z=85758209/153679680 then 8 else if z=61/144+1/25+1/36 then 3
  else if z=61/144 then 1 else 0

def edge (z l b : ℝ) := border z*(l+b)+fixed z

theorem boundary {m : ℕ} {z : ℝ} (spec : FocalExterior.Spec m z) (l b : ℝ) :
    FocalExterior.extra m (l+b)=edge z l b := by
  rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [FocalExterior.extra,edge,border,fixed] <;> ring

def Endpoint (y0 z p i r w f g j t y : ℝ) : Prop :=
  OK w (j*t^2-(164/1000)*w*(1-t)) ((z+t*(129/200-z-p-i))*w+f*(1+z-y0-t*(1+r/4)))
    ((X z p i-Y z p i*t)*w+g*t-f*t+left z*f+border z*(w+f)-3/2+t)
    (right z*f+w*V z+border z*(w+f)-1) y

def excess (y : ℝ) : ℝ :=
  if y=65/1000 then 1829 else if y=66/1000 then 106 else if y=67/1000 then 1136 else 0

def Fits (y0 z p i r e w h f g j a d : ℝ) : Prop :=
  let y := 724*(h-w*(651/100-rate p i+e))-cost p i*w-2*f-excess y0*f-fixed z*(w+f)
  0<w ∧ w*(651/100-rate p i+e)≤h ∧ Endpoint y0 z p i r w f g j a y ∧ Endpoint y0 z p i r w f g j d y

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
theorem charge {y0 n l b c z p i r e w h q m f g j a d : ℝ} (lo : 724≤n) (ha : a*l≤c) (hd : c≤d*l)
    (gate : Gate n l b c z p i (m+edge z l b)) (less : m≤e*n)
    (fee : q-edge z l b+r*c*b/4≤(1+z-y0)*l*b-c*b+left z*l+right z*b-c+2+excess y0)
    (fp : 0≤f) (jp : 0≤j) (fit : Fits y0 z p i r e w h f g j a d) : f*q+g*c+j*c^2-3/2*l-b+c≤h*n := by
  obtain ⟨pos,limit,left,right⟩ := fit
  have atZero := square pos left l b
  have atLeft := square pos right l b
  have price := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr limit)
  have pay := mul_le_mul_of_nonneg_left gate pos.le
  have cap := mul_le_mul_of_nonneg_left less pos.le
  have qfee := mul_le_mul_of_nonneg_left fee fp
  unfold edge at pay qfee
  have chord := mul_nonneg jp (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd))
  by_cases sign : 0≤f*b+f*r*b/4-g-1+f-j*(a+d)*l+w*((Y z p i)-(164/1000)*l-(129/200-z-p-i)*b)
  · linarith only [atZero,price,pay,cap,qfee,chord,mul_nonneg (sub_nonneg.mpr ha) sign]
  · linarith only [atLeft,price,pay,cap,qfee,chord,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) (le_of_not_ge sign)]


/-- At low c use the coefficient 17/5, at high c use 49/10.
Only the splitting point and the two square multipliers vary. -/
def Split (y z i r e h x w v : ℝ) : Prop :=
  Fits y z 0 i r e w (h-1287/100-(17/5)*e) (17/5) (-761/100) (1017/1000) 0 x ∧
  Fits y z 0 i r e v (h-1287/100-(49/10)*e) (49/10) (252/100) (347/1000) x 1

def Odd (y z p i r e h w : ℝ) : Prop :=
  Fits y z p i r e w (h-1197/100-(7/2)*e) (7/2) (-749/100) (710/1000) 0 1 ∨
  Fits y z p i r e w (h-1197/100-4*e) 4 (-550/100) (529/1000) 0 1

def Wide (y z p i j e h : ℝ) : Prop :=
  (∃ x w v, Split y z 0 (1+4/9) e h x w v) ∧
  (∃ x w v, Split y z i 1 e h x w v) ∧
  (∃ w, Odd y z p 0 (4/9) e h w) ∧
  (∃ w, Odd y z p j 0 e h w)

#print axioms charge
end
end JSP233.FlankSquare

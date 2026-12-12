module

public import Erdos272.Retention.N5600.GridProfile

@[expose] public section
namespace JSP233.LatticeSquare
noncomputable section
set_option autoImplicit false

def Gate (n l b c z p e : ℝ) : Prop :=
  (23359/80000)*l^2-z*l*b-(129/200-z-p)*c*b+b^2/2 ≤
    (21/2)*n+(403/10)*l-6*c+884+e

def OK (w j k u v r : ℝ) : Prop :=
  let a := (23359/40000)*w-2*j
  let d := a*w-k^2
  0<d ∧ w*u^2+2*k*u*v+a*v^2≤2*d*r

def Fits (z p r e w h f g j : ℝ) : Prop :=
  let y := 3000*(h-w*(21/2+e))-884*w-11*f
  0<w ∧ w*(21/2+e)≤h ∧
  OK w 0 (z*w+f*(1+z)) (403/10*w+4*f) (4*f) y ∧
  OK w j ((129/200-p)*w+f*(z-r/4)) ((403/10-6)*w+g+4*f) (4*f) y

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
theorem charge {n l b c z p r e w h q m f g j : ℝ} (lo : 3000≤n) (cp : 0≤c) (cl : c≤l)
    (gate : Gate n l b c z p m) (less : m≤e*n)
    (fee : q+r*c*b/4≤(1+z)*l*b-c*b+4*(l+b)+11)
    (fp : 0≤f) (jp : 0≤j) (fit : Fits z p r e w h f g j) : f*q+g*c+j*c^2≤h*n := by
  obtain ⟨pos,cost,a,d⟩ := fit
  have atZero := square pos a l b
  have atLeft := square pos d l b
  have price := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr cost)
  have pay := mul_le_mul_of_nonneg_left gate pos.le
  have cap := mul_le_mul_of_nonneg_left less pos.le
  have qfee := mul_le_mul_of_nonneg_left fee fp
  have chord := mul_nonneg (mul_nonneg jp cp) (sub_nonneg.mpr cl)
  by_cases sign : 0≤f*b+f*r*b/4-g-j*l+w*(6-(129/200-z-p)*b)
  · linarith only [atZero,price,pay,cap,qfee,chord,mul_nonneg cp sign]
  · linarith only [atLeft,price,pay,cap,qfee,chord,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr cl) (le_of_not_ge sign)]

def Pair (z p e w h f g j : ℝ) : Prop :=
  Fits z 0 1 e w h f g j ∧ Fits z p 0 e w h f g j

theorem start : Pair (85758209/153679680) (21/1000) (44/5) (163/5) 887 (5/2) 254 (79/50) :=
  by norm_num [Pair,Fits,OK]
theorem four : Pair (61/144) (1/36) (81/10) (293/10) 710 6 495 0 := by norm_num [Pair,Fits,OK]
theorem three : Pair (13/36) (1/16) 8 (229/10) 535 6 495 0 := by norm_num [Pair,Fits,OK]
theorem two : Pair (1/4) (13/144) (57/10) 16 342 6 495 0 := by norm_num [Pair,Fits,OK]
theorem half : Pair (1/4) (13/144) (16/5) 16 299 6 495 0 := by norm_num [Pair,Fits,OK]
theorem unit : Fits 0 0 0 3 (81/10) 196 6 495 0 := by norm_num [Fits,OK]
theorem one : Fits 0 0 0 (21/10) (81/10) 190 6 495 0 := by norm_num [Fits,OK]

#print axioms charge
end
end JSP233.LatticeSquare

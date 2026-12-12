module

public import Erdos272.Retention.N5600.GridProfile

@[expose] public section
namespace JSP233.CoverSquare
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
  let y := 3400*(h-w*(21/2+e))-884*w-11*f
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
theorem charge {n l b c z p r e w h q m f g j : ℝ} (lo : 3400≤n) (cp : 0≤c) (cl : c≤l)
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

def Fine (z e h : ℝ) : Prop :=
  (∃w,Fits z 0 1 e w h 6 495 0) ∧ (∃w,Fits z (1/16) 0 e w h 6 495 0)

theorem start : Fits (85758209/153679680) 0 0 (87/10) (192/5) 1010 (5/2) 254 (79/50) :=
  by norm_num [Fits,OK]
theorem four : Fits (61/144) 0 0 (81/10) (147/5) 805 6 495 0 := by norm_num [Fits,OK]
theorem three : Fine (13/36) 8 523 := by
  exact ⟨⟨229/10,by norm_num [Fits,OK]⟩,⟨228/10,by norm_num [Fits,OK]⟩⟩
theorem two : Fine (1/4) (9/2) 330 := by
  exact ⟨⟨16,by norm_num [Fits,OK]⟩,⟨156/10,by norm_num [Fits,OK]⟩⟩
theorem unit : Fits 0 0 0 3 (81/10) 185 6 495 0 := by norm_num [Fits,OK]
theorem one : Fits 0 0 0 2 (81/10) 176 6 495 0 := by norm_num [Fits,OK]

#print axioms charge
end
end JSP233.CoverSquare

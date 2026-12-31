module

public import Erdos272.Graded.N400.GradeCone

@[expose] public section
namespace JSP233.GradeCone
open GradeColumn GradeStrip
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

/-- A fixed ratio x=c/l yields a quadratic on the three widths. -/
def Ray {K : Type} [Field K] [LinearOrder K] (z p a t s q w j U D H G x : K) : Prop :=
  Corner G
    (w*(23359/80000+(164/1000+x/12)*(1-x))+j*(1-x^2)/2-
      1644/1000*max 0 (q*x^2-(s+t)*x*(1-x)))
    (w/2) (w*(z+(6438/10000-z)*x)+(1+t)*(1+z-(1+p)*x)-j*(1-x))
    ((U+x*H)/400+j*(1-a)*(1-x)) (D/400)

/-- Before accounting for the loss from the partially filled columns. -/
def form (z p a t w j U D H G n l b c : ℝ) :=
  G*n^2+w*(23359/80000*l^2+(164/1000*l+c/12)*(l-c)-z*l*b-(6438/10000-z)*c*b+b^2/2)-
    (1+t)*((1+z)*l*b-(1+p)*c*b)+j*((l-c)*(b-(1-a)*n)+(l^2-c^2)/2)-
    (U*l+D*b+H*c)*n/400

variable {n l b c z p a t s q w j U D H G x y : ℝ}

private theorem point (np : 0<n) (lp : 0≤l) (bp : 0≤b) (size : l+b≤n)
    (test : Ray z p a t s q w j U D H G x) :
    1.644*loss (x*l) l t s q < form z p a t w j U D H G n l b (x*l) := by
  have value := corner np lp bp size test
  have eq : loss (x*l) l t s q=max 0 (q*x^2-(s+t)*x*(1-x))*l^2 := by
    rw [loss,max_mul_of_nonneg _ _ (sq_nonneg _),zero_mul]
    congr 1
    ring
  rw [eq]
  unfold form
  linarith only [value]

theorem segment (np : 0<n) (lp : 0≤l) (bp : 0≤b) (size : l+b≤n)
    (lo : x*l≤c) (hi : c≤y*l)
    (wp : 0≤w) (jp : 0≤j) (qp : 0≤q) (sp : 0≤s+t)
    (left : Ray z p a t s q w j U D H G x) (right : Ray z p a t s q w j U D H G y) :
    1.644*loss c l t s q < form z p a t w j U D H G n l b c := by
  let f := form z p a t w j U D H G n l b
  have edge {r : ℝ} (test : Ray z p a t s q w j U D H G r) :
      0<f (r*l) ∧ 0<f (r*l)-1.644*(q*(r*l)^2-(s+t)*(r*l)*(l-r*l)) := by
    have h := point np lp bp size test
    change 1.644*max 0 (q*(r*l)^2-(s+t)*(r*l)*(l-r*l))<f (r*l) at h
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤1.644),mul_zero,max_lt_iff] at h
    exact ⟨h.1,sub_pos.mpr h.2⟩
  have both (g : ℝ → ℝ) (d : ℝ) (dp : 0≤d) (a : 0<g (x*l)) (e : 0<g (y*l))
      (shape : ∀ u, g u=g 0+(g 1-g 0+d)*u-d*u^2) : 0<g c :=
    arc lo hi g a e dp shape
  rw [loss,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤1.644),mul_zero,max_lt_iff]
  constructor
  · exact both f (w/12+j/2) (by positivity) (edge left).1 (edge right).1
      (by intro u; unfold f form; ring)
  apply sub_pos.mp
  exact both (fun u => f u-1.644*(q*u^2-(s+t)*u*(l-u)))
    (w/12+j/2+1.644*(q+(s+t))) (by positivity)
    (edge left).2 (edge right).2 (by intro u; unfold f form; ring)

end
end JSP233.GradeCone

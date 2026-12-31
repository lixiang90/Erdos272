module

public import Erdos272.Graded.N400.GradeList
public import Erdos272.Graded.N318.GradeChartQuote
import all Erdos272.Graded.N400.GradeRay

@[expose] public section
namespace JSP233.GradeChart
open GradeStrip GradeCone
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def ValidRow {K : Type} [Field K] [LinearOrder K] (γ α β z f y a o e x d t u v w j : K) : Prop :=
  let U := w*(673/100+α+f)+(1+t)*(f+1)+j/2-3*t/2
  let D := w*(f-1/2)+(1+t)*f-t
  let H := -w*y-1-j/2+β*u
  let V := 15/2*w+(7/4-3*o/2)*t+o-5/4+v/3
  let G := t*(1-o)^2/2-bump z d t-
    ((w+1+t)*e+γ*(ceilFee U D H V+γ*(95*w+4*(1+t))/400)+(γ-1)*5/4)/400
  0≤t ∧ 0≤w ∧ 0≤j ∧ j≤1+t ∧
    Ray z z a t 0 0 w j (γ*U) (γ*D) (γ*H) G x ∧
    Ray z z a t 0 0 w j (γ*U) (γ*D) (γ*H) G d

variable {γ α β n l b c z f y p r a o e E Q t u v w j x d : ℝ}

theorem exclude (mult : 1≤γ) (lo : 400≤γ*n) (size : l+b≤n) (cp : 0≤c) (cl : c≤l) (bp : 0≤b)
    (gate : Gate n l b c z f y E α) (head : Head n l b c z f p a E Q)
    (paid : Cost n l b c r o Q β t u v) (few : E≤e*n^2/400)
    (match0 : Compatible z p r) (dp : 0≤d) (left : x*l≤c) (right : c≤d*l) (ok : ValidRow γ α β z f y a o e x d t u v w j) : False := by
  obtain ⟨tp,wp,jp,jm,xx,dd⟩ := ok
  let U := w*(673/100+α+f)+(1+t)*(f+1)+j/2-3*t/2
  let D := w*(f-1/2)+(1+t)*f-t
  let H := -w*y-1-j/2+β*u
  let V := 15/2*w+(7/4-3*o/2)*t+o-5/4+v/3
  let Z := 95*w+4*(1+t)
  let G := t*(1-o)^2/2-bump z d t-((w+1+t)*e+γ*(ceilFee U D H V+γ*Z/400)+(γ-1)*5/4)/400
  have bound := segment (G:=G) (U:=γ*U) (D:=γ*D) (H:=γ*H)
    (by by_contra! hn; linarith only [lo,mul_nonpos_of_nonneg_of_nonpos (by linarith only [mult] : 0≤γ) hn] : 0<n)
    (cp.trans cl) bp size left right wp jp (by norm_num : (0:ℝ)≤0) (by linarith only [tp] : 0≤0+t) xx dd
  have pay := GradeCone.scale (U:=U) (D:=D) (H:=H) (V:=V) (Z:=Z) lo size cp cl bp (by unfold Z; positivity)
  obtain ⟨box,tri⟩ := head
  have gate' := mul_le_mul_of_nonneg_left gate wp
  have box' := mul_le_mul_of_nonneg_left box (sub_nonneg.mpr jm)
  have tri' := mul_le_mul_of_nonneg_left tri jp
  have few' := mul_le_mul_of_nonneg_left few (show 0≤w+1+t by positivity)
  have credit := GradeCone.rebate mult (by linarith only [cp,cl,size,bp]) lo size bp dp tp right match0
  dsimp only [form,G,V,H,D,U,Z] at pay bound
  unfold Cost at paid
  simp only [GradeColumn.loss,zero_mul,zero_add,zero_sub] at bound
  rw [max_eq_left (by linarith only [mul_nonneg (mul_nonneg tp cp) (sub_nonneg.mpr cl)] : -(t*c*(l-c))≤0)] at bound
  linarith only [bound,pay,gate',box',tri',few',paid,credit]

end
end JSP233.GradeChart

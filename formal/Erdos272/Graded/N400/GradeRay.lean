module

public import Erdos272.Graded.N400.GradeForm

@[expose] public section
namespace JSP233.GradeCone
open GradeColumn GradeStrip
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

section
variable {K : Type} [Field K] [LinearOrder K]

/-- Complete the square in the right height, including both signs of
the difference of the two heights. The remaining coefficient is rho. -/
def quad (t : K) := max 0 ((9/25+t)^2/(115148/100000)-28787/100000)
def line (t : K) :=
  let e := (9/25+t)/(57574/100000)-1
  2*(1+t)+max ((1/2+t)*e) ((3/2+t)*e)
def constant (t i : K) := (3/2+t)^2/(115148/100000)-1-2*t+3*i

def ceilFee (U D H V : K) := max (max V 0) (max (-D) (max (-U) (-(U+H))))

def bump (z d t : K) := max 0 ((1+t)*z*d/4-39/320)

/-- All conditions are rational if the two endpoints and five prices are. -/
def Pass (γ α β z f y a o e x d t i rho w j : K) : Prop :=
  let u := line t-(i+t-rho)
  let U := w*(673/100+α+f)+(1+t)*(f+1)+j/2-3*t/2
  let D := w*(f-1/2)+(1+t)*f-t
  let H := -w*y-1-j/2+β*u
  let V := 15/2*w+(7/4-3*o/2)*t+o-5/4+constant t i/3
  let G := t*(1-o)^2/2-bump z d t-
    ((w+1+t)*e+γ*(ceilFee U D H V+γ*(95*w+4*(1+t))/400)+(γ-1)*5/4)/400
  0≤t ∧ 0 ≤ i ∧ i≤1 ∧ 0≤rho ∧ rho ≤ i+t ∧ 0≤w ∧ 0≤j ∧ j≤1+t ∧
    Ray z z a t (rho-t) (quad t) w j (γ*U) (γ*D) (γ*H) G x ∧
    Ray z z a t (rho-t) (quad t) w j (γ*U) (γ*D) (γ*H) G d

end

variable {γ α β n l b c z f y p r a o e E Q t i rho w j x d : ℝ}

private theorem plan (tp : 0≤t) (ip : 0 ≤ i) (im : i≤1) (rp : 0≤rho) (rm : rho ≤ i+t) :
    Plan t (rho-t) (quad t) (line t-(i+t-rho)) (constant t i) := by
  let h := (9/25+t)/(57574/100000)-1
  have low : (1/2+t)*h≤max ((1/2+t)*h) ((3/2+t)*h) := le_max_left _ _
  have high : (3/2+t)*h≤max ((1/2+t)*h) ((3/2+t)*h) := le_max_right _ _
  have up : i+t≤line t := by
    change i+t≤2*(1+t)+max ((1/2+t)*h) ((3/2+t)*h)
    unfold h at *
    linarith only [low,sq_nonneg t,im,tp]
  refine ⟨tp,by linarith only [up,rp],by linarith only [rp],i+t-rho,sub_nonneg.mpr rm,?_⟩
  rw [sub_add_cancel,show rho-t+(i+t-rho)=i by ring]
  refine ⟨ip,im,tp,le_max_left _ _,by linarith only [up,ip,tp],?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold constant; linarith only [ip,tp,sq_nonneg t]
  · linarith only [show (9/25+t)^2/(115148/100000)-28787/100000≤quad t from le_max_right _ _]
  · unfold line; unfold h at low; linarith only [low]
  · unfold constant; linarith only [tp]
  · unfold line; unfold h at high; linarith only [high]
  · unfold constant; linarith

private theorem scale {U D H V Z : ℝ} (lo : 400≤γ*n) (size : l+b≤n)
    (cp : 0≤c) (cl : c≤l) (bp : 0≤b) (zp : 0≤Z) :
    V*n+U*l+D*b+H*c+Z ≤
      γ*(ceilFee U D H V+γ*Z/400)*n^2/400+γ*(U*l+D*b+H*c)*n/400 := by
  let M := ceilFee U D H V
  have mp : 0≤M := le_trans (le_max_right V 0) (le_max_left _ _)
  have vm : V≤M := le_trans (le_max_left _ _) (le_max_left _ _)
  have ma : max (-D) (max (-U) (-(U+H)))≤M := le_max_right _ _
  obtain ⟨md,mh⟩ := max_le_iff.mp ma
  obtain ⟨mu,mv⟩ := max_le_iff.mp mh
  have pos : 0≤M*n+U*l+D*b+H*c := by
    linarith only [mul_nonneg mp (sub_nonneg.mpr size),mul_nonneg (sub_nonneg.mpr md) bp,
      mul_nonneg (sub_nonneg.mpr mu) (sub_nonneg.mpr cl),mul_nonneg (sub_nonneg.mpr mv) cp]
  change V*n+U*l+D*b+H*c+Z≤γ*(M+γ*Z/400)*n^2/400+_
  linarith only [mul_nonneg (sub_nonneg.mpr lo) pos,
    mul_le_mul_of_nonneg_right vm (show 0≤n by linarith only [size,bp,cp,cl]),
    mul_nonneg zp (mul_nonneg (sub_nonneg.mpr lo) (show 0≤γ*n+400 by linarith only [lo]))]

/-- Even the weakest of the possible missing residue classes pays
at least the corresponding fraction of the loss at modulus two. -/
def Compatible (z p r : ℝ) : Prop :=
  (p=z ∧ r=0) ∨ 0<z ∧ 0≤p ∧ p≤z ∧ 0≤r ∧ r≤1/2 ∧ (z-p)*(39/320)≤z*(r^2/2-r/160)

theorem compatible {m k : ℕ} (row : Row m z f y) (key : k=0 ∨ 2≤k ∧ k≤m) :
    Compatible z (prior k z) (1/k) := by
  rcases key with rfl|⟨lo,hi⟩
  · exact .inl ⟨by simp [prior],by simp⟩
  right
  rcases row with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;>
    interval_cases k <;> norm_num [prior]

private theorem rebate (mult : 1≤γ) (np : 0≤n) (lo : 400≤γ*n) (size : l+b≤n) (bp : 0≤b) (dp : 0≤d)
    (tp : 0≤t) (right : c≤d*l) (ok : Compatible z p r) :
    (1+t)*(z-p)*c*b+5*r/2*n≤(r^2/2+bump z d t+(γ-1)*5/4/400)*n^2 := by
  have sp : 0≤bump z d t := le_max_left _ _
  rcases ok with ⟨rfl,rfl⟩|⟨zp,pp,le,rp,half,saving⟩
  · linarith only [mul_nonneg sp (sq_nonneg n),mul_nonneg (sub_nonneg.mpr mult) (sq_nonneg n)]
  have up : (1+t)*z*d/4-39/320≤bump z d t := le_max_right _ _
  have paid : (1+t)*(z-p)*d/4 ≤ r^2/2-r/160+bump z d t := by
    apply le_of_mul_le_mul_left _ zp
    linarith only [mul_le_mul_of_nonneg_right up (sub_nonneg.mpr le),mul_nonneg pp sp,saving]
  have cap : c*b≤d*n^2/4 := by
    have width : l*b≤n^2/4 := by
      linarith only [sq_nonneg (n-2*b),mul_le_mul_of_nonneg_right size bp]
    linarith only [mul_le_mul_of_nonneg_right right bp,mul_le_mul_of_nonneg_left width dp]
  have scale := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (show 0≤1+t by positivity) (sub_nonneg.mpr le))
  linarith only [scale,mul_le_mul_of_nonneg_right paid (sq_nonneg n),
    mul_nonneg (mul_nonneg rp np) (sub_nonneg.mpr lo),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr half) (sub_nonneg.mpr mult)) (sq_nonneg n)]

/-- A single rational certificate excludes a whole interval of ratios
simultaneously for all ground sizes with γ*n ≥ 400. -/
theorem exclude (mult : 1≤γ) (lo : 400≤γ*n) (size : l+b≤n) (cp : 0≤c) (cl : c≤l) (bp : 0≤b)
    (gate : Gate n l b c z f y E α) (head : Head n l b c z f p a E Q)
    (cost : Quote n l b c r o Q β) (few : E≤e*n^2/400)
    (match0 : Compatible z p r) (dp : 0≤d) (left : x*l≤c) (right : c≤d*l) (ok : Pass γ α β z f y a o e x d t i rho w j) : False := by
  obtain ⟨tp,ip,im,rp,rm,wp,jp,jm,xx,dd⟩ := ok
  have plan0 := plan tp ip im rp rm
  have paid := cost _ _ _ _ _ plan0
  let u := line t-(i+t-rho)
  let U := w*(673/100+α+f)+(1+t)*(f+1)+j/2-3*t/2
  let D := w*(f-1/2)+(1+t)*f-t
  let H := -w*y-1-j/2+β*u
  let V := 15/2*w+(7/4-3*o/2)*t+o-5/4+constant t i/3
  let Z := 95*w+4*(1+t)
  let G := t*(1-o)^2/2-bump z d t-((w+1+t)*e+γ*(ceilFee U D H V+γ*Z/400)+(γ-1)*5/4)/400
  have bound := segment (G:=G) (U:=γ*U) (D:=γ*D) (H:=γ*H)
    (by by_contra! hn; linarith only [lo,mul_nonpos_of_nonneg_of_nonpos (by linarith only [mult] : 0≤γ) hn] : 0<n)
    (cp.trans cl) bp size left right wp jp (show 0≤quad t from le_max_left _ _) plan0.2.2.1 xx dd
  have pay := scale (U:=U) (D:=D) (H:=H) (V:=V) (Z:=Z) lo size cp cl bp (by unfold Z; positivity)
  obtain ⟨box,tri⟩ := head
  have gate' := mul_le_mul_of_nonneg_left gate wp
  have box' := mul_le_mul_of_nonneg_left box (sub_nonneg.mpr jm)
  have tri' := mul_le_mul_of_nonneg_left tri jp
  have few' := mul_le_mul_of_nonneg_left few (show 0≤w+1+t by positivity)
  have credit := rebate mult (by linarith only [cp,cl,size,bp]) lo size bp dp tp right match0
  dsimp only [form,G,V,H,D,U,Z,u] at pay bound
  linarith only [bound,pay,gate',box',tri',few',paid,credit]

end
end JSP233.GradeCone

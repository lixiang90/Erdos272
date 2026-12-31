module

public import Erdos272.Graded.N318.GradeChartTest
import all Erdos272.Graded.N400.GradeColumn

@[expose] public section
namespace JSP233.GradeChart
open CoprimeDensity52 TotientRows208 ClippedLoss
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000

variable {a b m L h w R : ℕ}

def ray (m L a b : ℕ) := decide
  (L*L+115148*b≤115148*a ∨ (L≤57574*m ∧ L*m+b≤a+28787*m*m))

private theorem above (ok : ray m L a b=true) (low : m≤w) :
    L*w+b≤a+28787*w*w := by
  rcases of_decide_eq_true ok with bound|⟨slope,start⟩
  · have sq := sq_nonneg ((57574:ℤ)*w-L)
    linarith only [bound,sq]
  have lift := mul_nonneg (show 0≤(w:ℤ)-m by omega)
    (show 0≤28787*((w:ℤ)+m)-L by omega)
  linarith only [lift,start]

def cut (h : ℕ) := if h<2 then 3 else 5

private theorem saving (lo : 3≤h+w) (ww : 1≤w) :
    slots h (w+1)+cut h≤(h+1)*(w+1) := by
  have high : 2*(h+1)≤(h+1)*(w+1) := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have low : 2*(w+1)≤(h+1)*(w+1) ∨ h=0 := by
    by_cases z : h=0
    · exact .inr z
    exact .inl (Nat.mul_le_mul_right _ (by omega))
  unfold cut slots
  by_cases z : h=0
  · subst h; rw [show 0+1=1 by rfl,one_mul]; split_ifs <;> omega
  split_ifs <;> omega

def flank (m h k t u v e : ℕ) :=
  let slope := (36000+100*t)*h+50000+100*t+e
  let credit := 28787*h*h+100000+100*(1000+t)*slots h k+100*(u*h+v)+100*t*cut h+e*h
  ray m slope credit (150000*h+100*t*(h+1))

/-- For each height there are just two quadratic tests. Outside the
short initial segment no pair of coordinates needs separate evaluation. -/
def tail (R h : ℕ) (p : Plan) :=
  let (d,t,u,v) := p
  let k := skip d h
  let m := max k (R+1-h)
  decide (337<h+k) || (flank m h k t u v 0 && flank m h k t u v 100000)

private theorem big {d t u v : ℕ} (far : R<h+w) (ok : tail R h (d,t,u,v)=true)
    (lo : 3≤h+w) (hi : h+w≤337) (valid : skip d h≤w) :
    fits t u v (skip d h) h w := by
  let k := skip d h
  have low : max k (R+1-h)≤w := by unfold k;omega
  have bound := Nat.mul_le_mul_left t (saving lo ((Nat.le_add_left 1 _).trans valid))
  have both : flank (max k (R+1-h)) h k t u v 0=true ∧
      flank (max k (R+1-h)) h k t u v 100000=true := by
    exact (Bool.and_eq_true _ _).mp ((Bool.or_eq_true _ _).mp ok |>.resolve_left
      (fun err => by have e : 337<h+k := of_decide_eq_true err;omega))
  change fits t u v k h w
  unfold fits price
  apply (Nat.cast_le (α:=ℝ)).mp
  have saved := Nat.cast_le (α:=ℝ) |>.mpr bound
  rcases le_total w h with a|a
  · have step := Nat.cast_le (α:=ℝ) |>.mpr (above both.1 low)
    have p := GradeColumn.supply a (by omega) (by omega)
    push_cast at step saved ⊢
    linarith only [step,saved,p]
  have step := Nat.cast_le (α:=ℝ) |>.mpr (above both.2 low)
  have p := GradeColumn.supply a (by omega) (by omega)
  rw [DescentTriangle.flip] at p
  push_cast at step saved ⊢
  linarith only [step,saved,p]

def localTest (R : ℕ) (ps : List Plan) (h : ℕ) :=
  (List.range' 0 (R+1-h)).all fun w => decide (h+w<3) || ps.all (allows h w (value h w))

def highTest (R : ℕ) (ps : List Plan) (h : ℕ) := ps.all (tail R h)

theorem assemble {ps : List Plan}
    (near : (List.range' 0 (R+1)).all (localTest R ps)=true)
    (far : (List.range' 0 338).all (highTest R ps)=true) :
    ∀ p∈ps, Good p := by
  rintro ⟨d,t,u,v⟩ hp h w lo hi step
  by_cases short : h+w≤R
  · have hw := List.all_eq_true.mp (List.all_eq_true.mp near h
      (List.mem_range'_1.mpr ⟨by omega,by omega⟩)) w (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    have test := List.all_eq_true.mp ((Bool.or_eq_true _ _).mp hw |>.resolve_left
      (fun small => lo.not_gt (of_decide_eq_true small))) _ hp
    rw [value_eq] at test
    exact (of_decide_eq_true test).resolve_left step.not_gt
  exact big (show R<h+w by omega)
    (List.all_eq_true.mp (List.all_eq_true.mp far h
      (List.mem_range'_1.mpr ⟨by omega,by omega⟩)) _ hp) lo hi step

end JSP233.GradeChart

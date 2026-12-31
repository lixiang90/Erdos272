module

public import Erdos272.Graded.N318.GradeChart

@[expose] public section
namespace JSP233.GradeChart
open StaircaseGeometry CoprimeDensity52 TotientRows208 ClippedLoss
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

/-- One integer sum suffices for both the axes and the mixed rows. -/
def row (m a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => row m a i+if m.gcd (i+a)=1 then 1 else 0

private theorem row_axis (m i : ℕ) :
    row m 0 i=((Finset.range i).filter (m.Coprime ·)).card := by
  rw [Finset.card_filter]
  induction i with
  | zero => simp [row]
  | succ i ih =>
    rw [row,Finset.sum_range_succ,ih,Nat.add_zero]

private theorem row_mix (m i : ℕ) : row m 1 i=(Row m i).card := by
  rw [Row,Finset.card_filter]
  induction i with
  | zero => simp [row]
  | succ i ih =>
    rw [row,Finset.sum_Icc_succ_top (by omega),ih]

def axis : ℕ → ℕ
  | 0 => 0
  | i+1 => axis i+row (i+1) 0 (i+1)

def value (h : ℕ) : ℕ → ℕ
  | 0 => axis h
  | i+1 => value h i+row (i+1) 0 (i+1)+row (i+1) 1 h

private theorem axis_eq (h : ℕ) : axis h=phi h := by
  unfold phi
  induction h with
  | zero => simp [axis]
  | succ h ih => rw [axis,Finset.sum_Icc_succ_top (by omega),ih,row_axis,Nat.totient_eq_card_coprime]

theorem value_eq (h w : ℕ) : value h w=price h w := by
  have rows : (coprimeRectangle w h).card=∑ i∈Finset.Icc 1 w,(Row i h).card := by
    exact_mod_cast actual_rectangle_rows w h
  rw [price,rows]
  clear rows
  unfold phi
  induction w with
  | zero => simp [value,axis_eq,phi]
  | succ w ih =>
    rw [value,Finset.sum_Icc_succ_top (by omega),Finset.sum_Icc_succ_top (by omega),ih,
      row_axis,Nat.totient_eq_card_coprime,row_mix]
    omega

abbrev Plan := ℕ × ℕ × ℕ × ℕ

def skip (d h : ℕ) := (1000-d)*h/d+1

def allows (h w z : ℕ) (p : Plan) :=
  let (d,t,u,v) := p
  let k := skip d h
  decide (w<k ∨ 1000*(h*w+h+w)+t*slots h (w+1) ≤
    1000*z+(1000+t)*slots h k+u*h+v)

def tests (ps : List Plan) (h : ℕ) := (List.range' 0 (338-h)).all fun w =>
  decide (h+w<3) || ps.all (allows h w (value h w))

def Good (p : Plan) : Prop :=
  ∀ h w : ℕ,3≤h+w → h+w≤337 → skip p.1 h≤w → fits p.2.1 p.2.2.1 p.2.2.2 (skip p.1 h) h w

theorem good {ps : List Plan} (ok : (List.range' 0 338).all (tests ps)=true) :
    ∀ p∈ps, Good p := by
  rintro ⟨d,t,u,v⟩ hp h w lo hi step
  have hw := List.all_eq_true.mp (List.all_eq_true.mp ok h
    (List.mem_range'_1.mpr ⟨by omega,by omega⟩)) w (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  have test := List.all_eq_true.mp ((Bool.or_eq_true _ _).mp hw |>.resolve_left
    (fun small => lo.not_gt (of_decide_eq_true small))) _ hp
  rw [value_eq] at test
  exact (of_decide_eq_true test).resolve_left step.not_gt

end JSP233.GradeChart

module

public import Erdos272.Graded.N400.GradeRay

@[expose] public section
namespace JSP233.GradeCone
open GradeColumn GradeStrip
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

instance passDec (γ α β z f y a o e x d t i rho w j : ℚ) :
    Decidable (Pass γ α β z f y a o e x d t i rho w j) := by
  unfold Pass Ray Corner Test
  infer_instance

private theorem pass_cast {γ α β z f y a o e x d t i rho w j : ℚ}
    (pass : Pass γ α β z f y a o e x d t i rho w j) :
    Pass (γ:ℝ) α β z f y a o e x d t i rho w j := by
  have le (u v : ℚ) : u≤v ↔ (u:ℝ)≤v := by norm_cast
  have lt (u v : ℚ) : u<v ↔ (u:ℝ)<v := by norm_cast
  simp only [Pass,Ray,Corner,Test,ceilFee,quad,line,constant,bump,le,lt] at pass
  push_cast at pass
  exact pass

/-- Each list entry stores the right endpoint, the surcharge, the
credit spent on the first column and the two multipliers in thousandths. -/
abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ

def coefficients : ℕ → ℚ × ℚ × ℚ
  | 1 => (0,0,776/100)
  | 2 => (1/4,1/2,826/100)
  | 3 => (13/36,84/100,859/100)
  | _ => (61/144,13/12,879/100)

theorem lookup {m : ℕ} (low : 1≤m) (high : m≤4) :
    Row m (coefficients m).1 (coefficients m).2.1 (coefficients m).2.2 := by
  interval_cases m <;> norm_num [Row,coefficients]

def rate (a : ℕ) : ℚ := a/1000

def checks (γ α β : ℚ) (m a o e : ℕ) : ℕ → List Entry → Bool
  | x,[] => decide (1000≤x)
  | x,(d,t,h,w,j)::rs =>
    let v := coefficients m
    decide (Pass γ α β v.1 v.2.1 v.2.2 (rate a) (rate o) (rate e) (rate x) (rate d)
      (rate t) 1 (1+rate t-rate h) (rate w) (rate j)) && checks γ α β m a o e d rs

theorem run {γ α β : ℚ} {m a o e : ℕ} {n l b c p r E Q : ℝ}
    (mult : 1≤(γ:ℝ)) (lo : 400≤(γ:ℝ)*n) (size : l+b≤n)
    (cp : 0≤c) (cl : c<l) (bp : 0≤b)
    (gate : Gate n l b c (coefficients m).1 (coefficients m).2.1 (coefficients m).2.2 E α)
    (head : Head n l b c (coefficients m).1 (coefficients m).2.1 p (a/1000) E Q)
    (cost : Quote n l b c r (o/1000) Q β) (few : E≤(e/1000)*n^2/400)
    (compat : Compatible (coefficients m).1 p r) {rs : List Entry}
    (pass : checks γ α β m a o e 0 rs=true) : False := by
  have loop : ∀ (x : ℕ) (rows : List Entry),checks γ α β m a o e x rows=true →
      (rate x:ℝ)*l≤c → False := by
    intro x rows
    induction rows generalizing x with
    | nil =>
      intro h left
      rw [checks] at h
      have t := of_decide_eq_true h
      change 1000≤x at t
      have h' : 1≤(rate x:ℝ) := by
        unfold rate; push_cast
        linarith only [show (1000:ℝ)≤x by exact_mod_cast t]
      linarith only [mul_le_mul_of_nonneg_right h' (cp.trans cl.le),left,cl]
    | cons q rows ih =>
      rcases q with ⟨d,t,h,w,j⟩
      intro h0 left
      rw [checks,Bool.and_eq_true] at h0
      have ok := pass_cast (of_decide_eq_true h0.1)
      by_cases right : c≤(rate d:ℝ)*l
      · have pos : 0≤(rate d:ℝ) := by unfold rate; push_cast; positivity
        have eq (k : ℕ) : (rate k:ℝ)=(k:ℝ)/1000 := by simp [rate]
        rw [eq a,eq o,eq e] at ok
        exact exclude mult lo size cp cl.le bp gate head cost few compat pos left right ok
      exact ih d h0.2 (le_of_not_ge right)
  exact loop 0 rs pass (by simpa [rate] using cp)

end JSP233.GradeCone

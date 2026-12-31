module

public import Erdos272.Graded.N318.GradeChartRay

@[expose] public section
namespace JSP233.GradeChart
open GradeStrip GradeCone
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

instance passDec (γ α β z f y a o e x d t u v w j : ℚ) :
    Decidable (ValidRow γ α β z f y a o e x d t u v w j) := by
  unfold ValidRow Ray Corner Test
  infer_instance

private theorem pass_cast {γ α β z f y a o e x d t u v w j : ℚ}
    (pass : ValidRow γ α β z f y a o e x d t u v w j) :
    ValidRow (γ:ℝ) α β z f y a o e x d t u v w j := by
  have le (u v : ℚ) : u≤v ↔ (u:ℝ)≤v := by norm_cast
  have lt (u v : ℚ) : u<v ↔ (u:ℝ)<v := by norm_cast
  simp only [ValidRow,Ray,Corner,Test,ceilFee,bump,le,lt] at pass
  push_cast at pass
  exact pass

/-- The right endpoint, a plan valid up to at least this endpoint,
and the two multipliers in thousandths. -/
abbrev Part := ℕ × Plan × ℕ × ℕ

def rows (ps : List Plan) (γ α β : ℚ) (m a o e : ℕ) : ℕ → List Part → Bool
  | x,[] => decide (1000≤x)
  | x,(d,(D,t,u,v),w,j)::rs =>
    let b := coefficients m
    decide (1≤D ∧ D≤1000 ∧ d≤D ∧ (D,t,u,v)∈ps ∧
      ValidRow γ α β b.1 b.2.1 b.2.2 (rate a) (rate o) (rate e) (rate x) (rate d)
        (rate t) (rate u) (rate v) (rate w) (rate j)) && rows ps γ α β m a o e d rs

theorem certify {ps : List Plan} (live : ∀p∈ps,Good p) {γ α β : ℚ} {m a o e : ℕ} {n l b c p r E Q : ℝ}
    (mult : 1≤(γ:ℝ)) (lo : 400≤(γ:ℝ)*n) (size : l+b≤n)
    (cp : 0≤c) (cl : c<l) (bp : 0≤b)
    (gate : Gate n l b c (coefficients m).1 (coefficients m).2.1 (coefficients m).2.2 E α)
    (head : Head n l b c (coefficients m).1 (coefficients m).2.1 p (a/1000) E Q)
    (cost : Offer n l b c r (o/1000) Q β) (few : E≤(e/1000)*n^2/400)
    (compat : Compatible (coefficients m).1 p r) {rs : List Part}
    (pass : rows ps γ α β m a o e 0 rs=true) : False := by
  have loop : ∀ (x : ℕ) (ys : List Part),rows ps γ α β m a o e x ys=true →
      (rate x:ℝ)*l≤c → False := by
    intro x ys
    induction ys generalizing x with
    | nil =>
      intro h left
      rw [rows] at h
      have t := of_decide_eq_true h
      change 1000≤x at t
      have h' : 1≤(rate x:ℝ) := by
        unfold rate; push_cast
        linarith only [show (1000:ℝ)≤x by exact_mod_cast t]
      linarith only [mul_le_mul_of_nonneg_right h' (cp.trans cl.le),left,cl]
    | cons q ys ih =>
      rcases q with ⟨d,⟨D,t,u,v⟩,w,j⟩
      intro h0 left
      rw [rows,Bool.and_eq_true] at h0
      obtain ⟨v1,v2,dd,mem,ok0⟩ := of_decide_eq_true h0.1
      have ok := pass_cast ok0
      by_cases right : c≤(rate d:ℝ)*l
      · have pos : 0≤(rate d:ℝ) := by unfold rate; push_cast; positivity
        have eq (k : ℕ) : (rate k:ℝ)=(k:ℝ)/1000 := by simp [rate]
        rw [eq a,eq o,eq e,eq t,eq u,eq v] at ok
        have bound : 1000*c ≤ (D:ℝ)*l := by
          rw [eq d] at right
          linarith only [right,mul_le_mul_of_nonneg_right (show (d:ℝ)≤D by exact_mod_cast dd) (cp.trans cl.le)]
        have paid := cost D t u v (live _ mem) ⟨v1,v2⟩ bound
        exact GradeChart.exclude mult lo size cp cl.le bp gate head paid few compat pos left right ok
      exact ih d h0.2 (le_of_not_ge right)
  exact loop 0 rs pass (by simpa [rate] using cp)

end JSP233.GradeChart

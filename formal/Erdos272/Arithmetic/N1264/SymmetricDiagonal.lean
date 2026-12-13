module

public import Erdos272.Arithmetic.FrontierCheck209
public import Erdos272.Resources.LocalizedMiddle208

@[expose] public section
namespace JSP233.SymmetricSieve
open FrontierCheck209 SourceLookupData208 SourceLookupFast208 LocalizedMiddle208 MiddleJoint51
open scoped BigOperators
set_option autoImplicit false

private def scan : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | len+1,t,u =>
    let v := u + if t+1=1 then 0 else phi (t+1)
    decide (60787*(t+1)^2 ≤ 100000*(2*v+1)) && scan len (t+1) v

private theorem checked {k j u : ℕ} (hu : u=triangle phi j) (ok : scan k j u=true)
    (t : ℕ) (lo : j<t) (hi : t≤j+k) : 60787*t^2≤100000*(2*triangle phi t+1) := by
  induction k generalizing j u with
  | zero => omega
  | succ k ih =>
    subst u
    have eq : scan (k+1) j (triangle phi j) =
        (decide (60787*(j+1)^2≤100000*(2*triangle phi (j+1)+1)) &&
         scan k (j+1) (triangle phi (j+1))) := rfl
    rw [eq,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases one : t=j+1
    · exact one.symm ▸ ok.1
    exact ih (j:=j+1) rfl ok.2 (by omega) (by omega)

set_option maxRecDepth 20000
set_option maxHeartbeats 3600000

/-- The diagonal contributes the pair (1,1) precisely for a nonempty square. -/
theorem diagonal {t : ℕ} (hi : t≤1310) :
    (60787/100000)*(t:ℝ)^2 ≤ 2*((UpperTriangle 0 t).card:ℝ)+
      (if 0<t then (1:ℝ) else 0) := by
  by_cases hp : 0<t
  swap
  · simp [show t=0 by omega]
  rw [ite_eq_left hp,actual_triangle_totient]
  have check : scan 1310 0 0=true := by decide +kernel
  have h := checked (j:=0) rfl check t hp hi
  have eq : triangle phi t=TotientTriangle t := by
    rw [triangle_eq_sum,TotientTriangle]
    apply Finset.sum_congr rfl
    intro i hi'
    apply phi_correct
    exact (Finset.mem_Icc.mp hi').2.trans (hi.trans (by decide))
  rw [eq] at h
  have q : 60787*(t:ℝ)^2 ≤ 100000*(2*(TotientTriangle t:ℝ)+1) := by exact_mod_cast h
  linarith only [q]

#print axioms diagonal
end JSP233.SymmetricSieve

module

public import Erdos272.Retention.N6500.RowHall

@[expose] public section
namespace JSP233.FrontierRows
open Nat (totient)
set_option autoImplicit false

/- The small rows need at most six terms. The cut for the larger
windows is handled in one piece by the staircase estimate. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem small : ∀ m∈Finset.Ico 7 72, ∃ d∈Finset.Icc 1 6,
    2≤m-d ∧ d*((8*(m-1)+14)/15)≤∑ i∈Finset.Ioc (m-d) m, totient i := by decide +kernel

/-- Pool the final up to six rows, then repeat until the cut crosses B. -/
theorem suffix {M B u : ℕ} (lo : 6≤B) (high : M<72 ∨ M≤B) (bill : 15*u≤8*B+14) :
    ∃ y, 2≤y ∧ y≤B ∧ (M-y)*u ≤ ∑ i∈Finset.Ioc y M, totient i := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hm : M≤B
    · exact ⟨B,by omega,le_rfl,by rw [Nat.sub_eq_zero_of_le hm,zero_mul]; exact Nat.zero_le _⟩
    obtain ⟨d,hd,l,cost⟩ := small M (Finset.mem_Ico.mpr (by omega))
    have := Finset.mem_Icc.mp hd
    let j := M-d
    have r : j<M := by dsimp [j]; omega
    have w : (M-j)*u≤∑ i∈Finset.Ioc j M, totient i := by
      rw [show M-j=d by dsimp [j]; omega]
      exact (Nat.mul_le_mul_left d (by omega : u≤(8*(M-1)+14)/15)).trans cost
    by_cases hj : j≤B
    · exact ⟨j,l,hj,w⟩
    obtain ⟨y,yl,yb,z⟩ := ih j r (by omega)
    refine ⟨y,yl,yb,?_⟩
    rw [←Finset.sum_Ioc_consecutive totient (by omega : y≤j) r.le,
      show M-y=(j-y)+(M-j) by omega, Nat.add_mul]
    exact Nat.add_le_add z w

#print axioms suffix
end JSP233.FrontierRows

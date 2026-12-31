module

public import Erdos272.Graded.N318.GradeTrioMass

@[expose] public section
namespace JSP233.GradeTrio
open StarCompletion GradeWindow GradeMass GradeBlock GradePacking GradeRelay
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open GradeBelow (cost pairCost)
open GradeArcs (combined)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {N m v p q a b : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {P Q T J K : Finset ℤ}

/-- Two large intersections, with the second missing a point of the
first. Their overlap after erasing the root has size i. -/
def sumCost (n v d e i : ℕ) :=
  joint n (v-1) (v-1-d) (v-1-e) i+tails n d d+tails n e e

def top (n m v : ℕ) :=
  cost n 1 m+(cost n (v-2) (v-2)+2*(n+45))

private theorem move (lo : 290≤N) (p q : ℕ) :
    cost N p q≤cost 290 p q+p*q*(N-290) := by
  have eq : p*(q*(N+20)+121)=p*(q*(290+20)+121)+p*q*(N-290) := by
    conv => lhs; rw [show N=290+(N-290) by omega]
    ring
  unfold cost
  rw [eq]
  omega

private theorem shift (lo : 290≤N) (p q : ℕ) :
    tails N p q≤tails 290 p q+p*q*(N-290) := by
  unfold tails
  rw [←min_add_add_right]
  apply min_le_min (move lo p q)
  conv => lhs; rw [show N=290+(N-290) by omega]
  exact le_of_eq (by ring)

private def valid (v d e i : ℕ) : Prop :=
  (d=0 ∧ e=0 ∧ 3≤ i ∧ i≤v-4) ∨ (1≤e ∧ e≤d ∧ d≤2 ∧ i<v-1-d)

private instance (v d e i : ℕ) : Decidable (valid v d e i) := by unfold valid; infer_instance

private def slope (v d e i : ℕ) :=
  i*(v-1)+(v-1-d-i)*(v-1-e-i)+d*d+e*e

private theorem bounded {d e i : ℕ} (lo : 290≤N) (lv : 7≤v) (uv : v≤14)
    (ok : valid v d e i) : sumCost N v d e i≤cost N (v-2) (v-2)+2*(N+45) := by
  have table : (List.range' 7 8).all (fun v => (List.range 3).all fun d =>
      (List.range 3).all fun e => (List.range v).all fun i =>
        decide (valid v d e i → sumCost 290 v d e i≤cost 290 (v-2) (v-2)+2*(290+45) ∧
          slope v d e i≤(v-2)*(v-2)+2))=true := by decide +kernel
  have t := List.all_eq_true.mp table v (List.mem_range'_1.mpr ⟨lv,by omega⟩)
  have cond := ok
  unfold valid at cond
  obtain ⟨base,coeff⟩ := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp t d (List.mem_range.mpr (by omega))) e (List.mem_range.mpr (by omega)))
    i (List.mem_range.mpr (by omega))) ok
  have inc : sumCost N v d e i≤sumCost 290 v d e i+slope v d e i*(N-290) := by
    unfold sumCost joint slope
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (move lo _ _) (shift lo _ _))
      (shift lo _ _)) (shift lo _ _)).trans ?_
    exact le_of_eq (by ring)
  refine inc.trans ((Nat.add_le_add base (Nat.mul_le_mul_right _ coeff)).trans ?_)
  have room : (v-2).choose 2*(v-2)≤(v-2)*((v-2)*(290+20)+121) := by
    interval_cases v <;> decide
  unfold cost

  have eq : (v-2)*((v-2)*(N+20)+121)+2*(N+45)=
      (v-2)*((v-2)*(290+20)+121)+2*(290+45)+((v-2)*(v-2)+2)*(N-290) := by
    conv => lhs; rw [show N=290+(N-290) by omega]
    ring
  omega

end JSP233.GradeTrio

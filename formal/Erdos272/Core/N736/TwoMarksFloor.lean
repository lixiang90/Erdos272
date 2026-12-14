module

public import Erdos272.Core.N736.TwoMarksSource
public import Erdos272.Certificates.N764.BalanceFloor

@[expose] public section
namespace JSP233.TwoMarksFloor
open StarCompletion PrivatePairExistence SourceBridge208 IntrinsicTriples208
open RowSieve (unit)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Apply the pair term at lengths 12 to 15. The cap keeps the estimate
valid even if the actual core is longer than the certified lower bound. -/
def value (t e : ℕ) :=
  if 12≤t ∧ t≤15 then max (BalanceFloor.value t e)
    (e*unit t + min (e.choose 2*2) (e*7)) else BalanceFloor.value t e

private theorem table : ∀ t ∈ Finset.Icc 12 15, unit t+7≤unit 16 ∧
    ∀ a ∈ Finset.Icc t 15, unit t≤unit a := by
  decide +kernel

theorem intrinsic {N t e : ℕ} {S : Finset ℤ} (hi : N≤2^18) (inside : S⊆Ground N)
    (bad : ¬IsAP S) (two : 2≤S.card) (top : S.card≤225)
    (core : t≤MaxAPSize S) (few : e≤Defect S) : value t e≤(Pool S).card := by
  have old := BalanceFloor.intrinsic hi inside bad two top core few
  unfold value
  split
  swap
  · exact old
  next h =>
    refine max_le old ?_
    obtain ⟨cap,mono⟩ := table t (Finset.mem_Icc.mpr h)
    by_cases small : MaxAPSize S≤15
    · refine le_trans ?_ (TwoMarksSieve.source two (h.1.trans core) small)
      exact Nat.add_le_add (Nat.mul_le_mul few (mono _ (Finset.mem_Icc.mpr ⟨core,small⟩)))
        ((min_le_left ..).trans (Nat.mul_le_mul_right 2 (Nat.choose_le_choose 2 few)))
    have bigger := RowSieve.intrinsic two top (by omega : 16≤MaxAPSize S) few
    have bound := (Nat.mul_le_mul_left e cap).trans bigger
    rw [Nat.mul_add] at bound
    exact le_trans (Nat.add_le_add le_rfl (min_le_right ..)) bound

#print axioms intrinsic
end JSP233.TwoMarksFloor

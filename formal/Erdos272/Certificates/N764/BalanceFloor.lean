module

public import Erdos272.Capacity.N20258.UniformCardPool20258
public import Erdos272.Core.N6500.RowUnit

@[expose] public section
namespace JSP233.BalanceFloor
open StarCompletion PrivatePairExistence SourceBridge208 IntrinsicTriples208
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

/-- With at least one point outside the core we can also price the
whole set at size t+1. Keep a short table for the small intervals. -/
def one (t : ℕ) := ([0,0,0,2,4,6,10,14,18,22,30,34,44,50,56,64,78,84,100,108,118,128,148,156,174,186,202,214,240,248,276,292,310,326,348,360,394,412,434,450,488,500,540,560,582,604,648,664,704,724,754,778,828,846,884,908,942,970,1026,1042,1100,1130,1164,1196,1242,1262,1326,1358,1400,1424,1492,1516,1586,1622,1660,1696,1754,1778,1854,1886,1938,1978,2058,2082,2144,2186] : List ℕ).getD (min 85 t) 0

private theorem table : ∀ i ∈ Finset.range 86, one i ≤ UniformNumeric84364.value (i+1) := by
  decide +kernel

def value (t e : ℕ) := max (e*RowSieve.unit t) (if e=1 then one t else 0)

theorem intrinsic {N t e : ℕ} {S : Finset ℤ} (hi : N≤2^18) (inside : S⊆Ground N)
    (bad : ¬IsAP S) (two : 2≤S.card) (top : S.card≤225)
    (core : t≤MaxAPSize S) (few : e≤Defect S) : value t e≤(Pool S).card := by
  refine max_le (RowSieve.intrinsic two top core few) ?_
  split
  · next h =>
    by_cases low : t≤2
    · interval_cases t <;> exact Nat.zero_le _
    have bound := table (min 85 t) (Finset.mem_range.mpr (by omega))
    have eq : one (min 85 t) = one t := by simp [one]
    rw [eq] at bound
    exact UniformCardPool20258.pool_floor hi inside bad (by omega) (by omega)
      (by unfold Defect at few; omega) bound
  exact Nat.zero_le _

#print axioms intrinsic
end JSP233.BalanceFloor

module

public import Erdos272.Core.N6500.RowSieve
public import Erdos272.Core.N180000.AnalyticCore180000

@[expose] public section
namespace JSP233.RowSieve
open StarCompletion SourceBridge208 IntrinsicTriples208 CoreUnionSource200000
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3800000

/-- A monotone minorant of the sieve, capped at 105. The dips at 31, 61
and 91 require lowering the preceding value. -/
def unit (t : ℕ) :=
  [0,0,1,2,4,6,10,11,17,21,27,30,41,43,55,60,67,75,
   93,96,115,121,132,141,166,170,190,201,220,230,263,263,293,309,328,343,
   371,377,413,430,456,468,516,517,560,578,599,620,673,681,727,742,774,796,
   856,865,907,927,962,989,1059,1059,1119,1148,1181,1213,1272,1277,1344,1374,1427,1438,
   1519,1531,1603,1638,1674,1708,1781,1788,1873,1897,1951,1990,2090,2092,2155,2196,2254,2290,
   2397,2397,2469,2511,2570,2615,2701,2717,2819,2854,2920,2950,3068,3079,3184,3228].getD (min 105 t) 0

private theorem small {a : ℕ} (hi : a<114) : unit a≤limit a ∧ unit a≤unit (a+1) := by
  have test : ∀ j∈Finset.range 114, unit j≤limit j ∧ unit j≤unit (j+1) := by decide +kernel
  exact test a (Finset.mem_range.mpr hi)

private theorem mono : Monotone unit := by
  apply monotone_nat_of_le_succ
  intro a
  by_cases low : a<114
  · exact (small low).2
  unfold unit
  rw [show min 105 a=min 105 (a+1) by omega]

theorem intrinsic {S : Finset ℤ} {t e : ℕ} (two : 2≤S.card) (top : S.card≤225)
    (core : t≤MaxAPSize S) (few : e≤Defect S) : e*unit t≤(Pool S).card := by
  apply (Nat.mul_le_mul few (mono core)).trans
  by_cases low : MaxAPSize S<114
  · exact (Nat.mul_le_mul_left _ (small low).1).trans (source two)
  apply le_trans _ (actual_union_core_source two)
  apply Nat.mul_le_mul_left
  rw [show unit (MaxAPSize S)=unit 105 by unfold unit; rw [min_eq_left (by omega : 105≤MaxAPSize S)]; rfl]
  exact AnalyticCore180000.floor_small (t:=114) (by omega)
      ((maxAPSize_le_card S).trans (by omega)) (by decide) (by decide)

#print axioms intrinsic
end JSP233.RowSieve

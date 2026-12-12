module

public import Erdos272.Certificates.N11000.SourceBands

@[expose] public section
namespace JSP233.SpacingWindow
open StarCompletion SourceBridge208 IntrinsicTriples208 CoreUnionSource200000
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Keep the exact rounding in the prime union bound for small cores.
Beyond 103 the existing quadratic estimate dominates the entire range. -/
def unit (t : ℕ) := if 20≤t ∧ t≤101 then (27*t*t-35*t)/100 else AnchorWindow.unit t

private theorem small {a : ℕ} (lo : 20≤a) (hi : a<104) :
    27*a*a-35*a < 100*(UnitBound a+1) := by
  have checked : ∀ j∈Finset.Ico 20 104,27*j*j-35*j < 100*(UnitBound j+1) := by
    decide +kernel
  exact checked a (Finset.mem_Ico.mpr ⟨lo,hi⟩)

theorem intrinsic {S : Finset ℤ} {t e : ℕ} (two : 2≤S.card) (top : S.card≤225)
    (core : t≤MaxAPSize S) (few : e≤Defect S) : e*unit t≤(Pool S).card := by
  by_cases range : 20≤t ∧ t≤101
  swap
  · rw [unit,ite_eq_right range]
    exact AnchorWindow.intrinsic two top core few
  rw [unit,ite_eq_left range]
  apply le_trans _ (actual_union_core_source two)
  apply Nat.mul_le_mul few
  let a := MaxAPSize S
  have mono {b : ℕ} (tb : t≤b) : 27*t*t-35*t≤27*b*b-35*b := by
    have diff := Nat.mul_le_mul_right (b-t) (by omega : 35≤27*t)
    have len : 27*t*t+27*t*(b-t)=27*t*b := by rw [←Nat.mul_add,Nat.add_sub_of_le tb]
    have r : 27*t*b≤27*b*b := Nat.mul_le_mul_right b (by omega)
    omega
  by_cases low : a<104
  · have test := small (by omega : 20≤a) low
    have inc := mono core
    change (27*t*t-35*t)/100≤UnitBound a
    change 27*t*t-35*t≤27*a*a-35*a at inc
    omega
  · apply AnalyticCore180000.floor_small (t:=104) (by omega)
      ((maxAPSize_le_card S).trans (by omega)) (by decide)
    have inc := mono range.2
    omega

#print axioms intrinsic
end JSP233.SpacingWindow

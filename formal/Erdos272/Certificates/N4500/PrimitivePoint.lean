module

public import Erdos272.Certificates.N4500.PrimitiveCharge

@[expose] public section
namespace JSP233.PrimitiveWindow
open RowWindow (Row)
open StarCompletion PrivatePairExistence SourceBridge208 FirstSparseCut20258
open PopulationRanges20258 PopulationBands20258 IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false

/-- Moving to the upper end of the core interval can only lose anchor credit.
Above defect 17 no mark is applicable, and all other credits are increasing. -/
private theorem compare {rs : List Row} {c d t e : ℕ} (valid : rs.all Row.valid=true)
    (upper : c≤t) (lower : e≤d) (stable : d=e ∨ 17<e) : RowWindow.pay rs t e≤RowWindow.pay rs c d := by
  induction rs with
  | nil => exact le_rfl
  | cons z rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    apply Nat.add_le_add _ (ih valid.2)
    cases z with
    | mark a k w =>
      have lim : k≤17 := of_decide_eq_true valid.1
      by_cases yes : t≤a ∧ e≤k
      · have eq : d=e := stable.resolve_right (by omega)
        simp only [Row.pay,ite_eq_left yes,eq,ite_eq_left (And.intro (upper.trans yes.1) yes.2)]
        exact le_rfl
      · simp only [Row.pay,ite_eq_right yes,Nat.zero_le]
    | pin a k w =>
      by_cases hit : t≤a
      · simp only [Row.pay,ite_eq_left hit,ite_eq_left (upper.trans hit)]
        exact Nat.mul_le_mul_left _ (min_le_min le_rfl lower)
      · simp only [Row.pay,ite_eq_right hit,Nat.zero_le]

theorem point {rs : List Row} {l h a : ℕ} {S : Finset ℤ}
    (ok : rs.all Row.valid=true) (base : 19≤l) (big : l≤S.card)
    (top : S.card≤225) (bad : ¬IsAP S) (start : a≤MaxAPSize S)
    {bs : List ℕ} (checks : RowWindow.cells rs l h a bs=true) :
    h≤(Pool S).card+RowWindow.pay rs (MaxAPSize S) (Defect S) := by
  have pos := MixedCore200000.crooked_defect_positive (by omega : 2≤S.card) bad
  have core := maxAPSize_le_card S
  have cell {j b : ℕ} (low : j≤MaxAPSize S) (high : MaxAPSize S≤b)
      (checked : RowWindow.interval rs l h j b=true) : h≤(Pool S).card+RowWindow.pay rs (MaxAPSize S) (Defect S) := by
    let i := min 17 (Defect S-1)
    let e := max (i+1) (l-b)
    have test : h≤max (e*RowSieve.unit j) (SourceWindow.tailFloor l b)+RowWindow.pay rs b e := of_decide_eq_true (List.all_eq_true.mp checked i
      (List.mem_range.mpr (by dsimp only [i]; omega)))
    have few : e≤Defect S := by unfold e i Defect; unfold Defect at pos; omega
    have stable : Defect S=e ∨ 17<e := by unfold e i; omega
    exact test.trans (Nat.add_le_add (max_le (RowSieve.intrinsic (by omega) top low few)
      (SourceWindow.tail_le (by omega) big top high)) (compare ok high few stable))
  induction bs generalizing a with
  | nil => exact cell start (core.trans top) checks
  | cons b bs ih =>
    simp only [RowWindow.cells,Bool.and_eq_true] at checks
    by_cases le : MaxAPSize S≤b
    · exact cell start le checks.1
    · exact ih (by omega) checks.2

/-- A deficit in the size of the smallest member reduces the number of
anchor pairs. Only members containing c can use the resulting credit. -/
def short (rs : List Row) (l h x y : ℕ) : Bool :=
  (List.range l).all fun i =>
    let d := i+1
    decide (h≤x+d*y) || (List.range (l-d)).all fun t =>
      let e := l-d-t
      decide (t<2 ∨ h≤max (e*RowSieve.unit t) (SourceWindow.tailFloor (l-d) t)+pay rs l t e+(x+d*y))

theorem local_bound {rs : List Row} {l h x y : ℕ} {bs : List ℕ} {S : Finset ℤ}
    (ok : rs.all Row.valid=true) (base : 19≤l) (two : 2≤S.card)
    (top : S.card≤225) (bad : ¬IsAP S)
    (checks : RowWindow.cells rs l h 2 bs=true) (low : short rs l h x y=true) :
    h ≤ (Pool S).card + pay rs l (MaxAPSize S) (Defect S) +
      (if S.card<l then x+(l-S.card)*y else 0) := by
  have le := maxAPSize_le_card S
  have start := two_le_maxAPSize two
  split
  swap
  · next big =>
    have eq : l≤MaxAPSize S+Defect S := by unfold Defect; omega
    rw [same eq,Nat.add_zero]
    exact point ok base (by omega) top bad start checks
  next small =>
    have pos := MixedCore200000.crooked_defect_positive two bad
    have proper : MaxAPSize S<S.card := by unfold Defect at pos; omega
    have cut := List.all_eq_true.mp low (l-S.card-1) (List.mem_range.mpr (by omega))
    simp only [show l-S.card-1+1=l-S.card by omega,show l-(l-S.card)=S.card by omega] at cut
    rcases Bool.or_eq_true_iff.mp cut with done|remaining
    · exact (of_decide_eq_true done).trans (Nat.le_add_left ..)
    have hit := of_decide_eq_true (List.all_eq_true.mp remaining _ (List.mem_range.mpr proper))
    have paid := hit.resolve_left (not_lt.mpr start)
    have core := RowSieve.intrinsic two top (le_refl (MaxAPSize S)) (le_refl (Defect S))
    have extra := SourceWindow.tail_le (by omega) (le_refl S.card) top (le_refl (MaxAPSize S))
    exact paid.trans (Nat.add_le_add (Nat.add_le_add (max_le core extra) le_rfl) le_rfl)

#print axioms local_bound
end JSP233.PrimitiveWindow

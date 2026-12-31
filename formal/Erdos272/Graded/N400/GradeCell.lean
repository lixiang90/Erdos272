module

public import Erdos272.Graded.N400.GradeNear
public import Erdos272.Certificates.N712.GapCorePoint
import all Erdos272.Certificates.N712.GapCorePoint

@[expose] public section
namespace JSP233.GradeCell
open GapCorePoint (boost)
open RowWindow (Row)
open PrimitiveWindow (pay same)
open JointWindow (chargeAt mono prefixCost)
open OffsetLine (natural special)
open StarCompletion PrivatePairExistence SourceBridge208 FirstSparseCut20258
open PopulationRanges20258 PopulationBands20258 IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false
/-- The interval check of GapCorePoint with the small-core bound at both
the full-sized and short sources. Keep the old single-mark exception. -/
def short (rs ts : List Row) (j l h K : ℕ) (ys : List ℕ) : Bool :=
  (List.range (l-K-1)).all fun i =>
    let d := i+1
    decide (h≤ys.getD i 0) || (List.range (l-d)).all fun t =>
      let e := l-d-t
      decide (t<2 ∨ h≤max (GradeMinor.value t e) (SourceWindow.tailFloor (l-d) t)+(pay rs l t e+pay ts j t e)+ys.getD i 0)

def interval (rs : List Row) (l h ρ a b : ℕ) : Bool :=
  (List.range 18).all fun i =>
    let e := max (i+1) (l-b)
    let w := max (GradeMinor.value a e) (SourceWindow.tailFloor l b)
    decide (h≤boost w ρ (max (l-1) a) e+RowWindow.pay rs b e)

def cells (rs : List Row) (l h ρ : ℕ) : ℕ → List ℕ → Bool
  | a, [] => interval rs l h ρ a 225
  | a, b::bs => interval rs l h ρ a b && cells rs l h ρ (b+1) bs

theorem point {rs : List Row} {l h ρ a : ℕ} {S : Finset ℤ} {N : ℕ}
    (hiN : N≤2^18) (inside : S⊆Ground N)
    (ok : rs.all Row.valid=true) (base : 2≤l) (big : l≤S.card)
    (top : S.card≤225) (bad : ¬IsAP S) (start : a≤MaxAPSize S)
    {bs : List ℕ} (checks : cells rs l h ρ a bs=true) :
    h≤(Pool S).card+(if special l S then ρ else 0)+RowWindow.pay rs (MaxAPSize S) (Defect S) := by
  have pos := MixedCore200000.crooked_defect_positive (by omega : 2≤S.card) bad
  have core := maxAPSize_le_card S
  have cell {j b : ℕ} (low : j≤MaxAPSize S) (high : MaxAPSize S≤b)
      (checked : interval rs l h ρ j b=true) : h≤(Pool S).card+(if special l S then ρ else 0)+RowWindow.pay rs (MaxAPSize S) (Defect S) := by
    let i := min 17 (Defect S-1)
    let e := max (i+1) (l-b)
    have test : h≤boost (max (GradeMinor.value j e) (SourceWindow.tailFloor l b)) ρ (max (l-1) j) e+RowWindow.pay rs b e := of_decide_eq_true (List.all_eq_true.mp checked i
      (List.mem_range.mpr (by dsimp only [i]; omega)))
    have few : e≤Defect S := by unfold e i Defect; unfold Defect at pos; omega
    have stable : Defect S=e ∨ 17<e := by unfold e i; omega
    apply test.trans (Nat.add_le_add _ (GapCorePoint.compare ok high few stable))
    have cap := max_le (GradeMinor.intrinsic hiN inside bad (by omega) top low few)
      (SourceWindow.tail_le (by omega) big top high)
    unfold boost
    split
    · next one =>
      have single : Defect S=1 := by omega
      apply max_le (cap.trans (Nat.le_add_right ..))
      split
      · exact (min_le_left ..).trans (Nat.add_le_add_right cap _)
      next no =>
        have enough : natural (MaxAPSize S)≤(Pool S).card :=
          le_of_not_gt (fun lt => no ⟨big,single,lt⟩)
        have len : max (l-1) j≤MaxAPSize S := by unfold Defect at single; omega
        exact (min_le_right ..).trans ((OffsetLine.increases len).trans (by omega))
    exact cap.trans (Nat.le_add_right ..)
  induction bs generalizing a with
  | nil => exact cell start (core.trans top) checks
  | cons b bs ih =>
    simp only [cells,Bool.and_eq_true] at checks
    by_cases le : MaxAPSize S≤b
    · exact cell start le checks.1
    · exact ih (by omega) checks.2

theorem local_bound {rs ts : List Row} {j l h ρ K v : ℕ} {ys : List ℕ} {bs : List ℕ} {S : Finset ℤ} {N : ℕ}
    (hiN : N≤2^18) (inside : S⊆Ground N)
    (sv : v≤S.card) (ok : (rs++ts).all Row.valid=true) (jl : j≤l) (base : 2≤l) (two : 2≤S.card)
    (top : S.card≤225) (bad : ¬IsAP S)
    (checks : cells (rs++ts) l h ρ 2 bs=true) (low : short rs ts j l h K ys=true) :
    h ≤ (Pool S).card + (if special l S then ρ else 0) + (pay rs l (MaxAPSize S) (Defect S)+pay ts j (MaxAPSize S) (Defect S)) +
      (if S.card<l then chargeAt ys l K h v else 0) := by
  have le := maxAPSize_le_card S
  have start := two_le_maxAPSize two
  by_cases small : S.card<l
  swap
  · rw [ite_eq_right small]
    have eq : l≤MaxAPSize S+Defect S := by unfold Defect; omega
    rw [same eq,same (jl.trans eq),Nat.add_zero]
    have join : ∀ t e, RowWindow.pay rs t e+RowWindow.pay ts t e = RowWindow.pay (rs++ts) t e := by
      intro t e; simp [RowWindow.pay]
    rw [join]
    exact point hiN inside ok base (by omega) top bad start checks
  · rw [ite_eq_left small]
    by_cases easy : v≤K
    · rw [chargeAt,ite_eq_left easy]; omega
    have lift : ys.getD (l-S.card-1) 0 ≤ chargeAt ys l K h v := by
      rw [chargeAt,ite_eq_right easy]
      apply le_trans _ (mono ys (show l-S.card-1+1≤l-v by omega))
      rw [prefixCost]
      exact le_max_right ..
    refine le_trans ?_ (Nat.add_le_add_left lift _)
    have pos := MixedCore200000.crooked_defect_positive two bad
    have proper : MaxAPSize S<S.card := by unfold Defect at pos; omega
    have cut := List.all_eq_true.mp low (l-S.card-1) (List.mem_range.mpr (by omega))
    simp only [show l-S.card-1+1=l-S.card by omega,show l-(l-S.card)=S.card by omega] at cut
    rcases Bool.or_eq_true_iff.mp cut with done|remaining
    · exact (of_decide_eq_true done).trans (Nat.le_add_left ..)
    have hit := of_decide_eq_true (List.all_eq_true.mp remaining _ (List.mem_range.mpr proper))
    have paid := hit.resolve_left (not_lt.mpr start)
    have core := GradeMinor.intrinsic hiN inside bad two top (le_refl (MaxAPSize S)) (le_refl (Defect S))
    have extra := SourceWindow.tail_le (by omega) (le_refl S.card) top (le_refl (MaxAPSize S))
    exact paid.trans (Nat.add_le_add (Nat.add_le_add ((max_le core extra).trans (Nat.le_add_right ..)) le_rfl) le_rfl)

end JSP233.GradeCell

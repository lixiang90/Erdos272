module

public import Erdos272.Certificates.N1160.TwinCharge
public import Erdos272.Certificates.N1310.Dual1310Flex

@[expose] public section
namespace JSP233.JointWindow
open PairedWindow (point)
open PrimitiveWindow (pay same)
open APClasses88404 StarCompletion PrivatePairExistence SourceBridge208
open PopulationRanges20258 PopulationBands20258 IntrinsicTriples208
open RowWindow (Row)
open Width1360Window (fits)
open scoped Classical BigOperators
set_option autoImplicit false

/-- At cutoff v at most N sets are shorter than v. For the next r-v
sizes use the largest unpaid amount among just those sizes. -/
def prefixCost (ys : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (prefixCost ys i) (ys.getD i 0)

def chargeAt (ys : List ℕ) (r K h v : ℕ) :=
  if v≤K then h else prefixCost ys (r-v)

theorem mono (ys : List ℕ) : Monotone (prefixCost ys) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [prefixCost]
  exact le_max_left _ _

def short (rs ts : List Row) (j l h K : ℕ) (ys : List ℕ) : Bool :=
  (List.range (l-K-1)).all fun i =>
    let d := i+1
    decide (h≤ys.getD i 0) || (List.range (l-d)).all fun t =>
      let e := l-d-t
      decide (t<2 ∨ h≤max (e*RowSieve.unit t) (SourceWindow.tailFloor (l-d) t)+(pay rs l t e+pay ts j t e)+ys.getD i 0)

theorem local_bound {rs ts : List Row} {j l h K v : ℕ} {ys : List ℕ} {bs : List ℕ} {S : Finset ℤ}
    (sv : v≤S.card) (ok : (rs++ts).all Row.valid=true) (jl : j≤l) (base : 2≤l) (two : 2≤S.card)
    (top : S.card≤225) (bad : ¬IsAP S)
    (checks : RowWindow.cells (rs++ts) l h 2 bs=true) (low : short rs ts j l h K ys=true) :
    h ≤ (Pool S).card + (pay rs l (MaxAPSize S) (Defect S)+pay ts j (MaxAPSize S) (Defect S)) +
      (if S.card<l then chargeAt ys l K h v else 0) := by
  have le := maxAPSize_le_card S
  have start := two_le_maxAPSize two
  split
  swap
  · next big =>
    have eq : l≤MaxAPSize S+Defect S := by unfold Defect; omega
    rw [same eq,same (jl.trans eq),Nat.add_zero]
    have join : ∀ t e, RowWindow.pay rs t e+RowWindow.pay ts t e = RowWindow.pay (rs++ts) t e := by
      intro t e; simp [RowWindow.pay]
    rw [join]
    exact point ok base (by omega) top bad start checks
  next small =>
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
    have core := RowSieve.intrinsic two top (le_refl (MaxAPSize S)) (le_refl (Defect S))
    have extra := SourceWindow.tail_le (by omega) (le_refl S.card) top (le_refl (MaxAPSize S))
    exact paid.trans (Nat.add_le_add (Nat.add_le_add (max_le core extra) le_rfl) le_rfl)

#print axioms local_bound
end JSP233.JointWindow

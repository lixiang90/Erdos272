module

public import Erdos272.Graded.N400.GradeCross
public import Erdos272.Graded.N365.GradeBelowRetain

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39 GradeEscape GradeCross
open GradeRange (chunk)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

private def loss (n : ℕ) := 36*(n+10)/11

private theorem checks (n : ℕ) (lo : 339≤n) (hi : n≤399) :
    budgetFits n (cap n) (loss n)=true := by
  have rows : (List.range' 339 61).all (fun i => budgetFits i (cap i) (loss i))=true := by
    iterate 12 (apply chunk 5; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact List.all_eq_true.mp rows n (List.mem_range'_1.mpr ⟨lo,by omega⟩)

/-- Some escaping AP lies entirely on one side of the root. A crossing AP
with step at least three would also force at least 51 avoiding intervals. -/
theorem orientation {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 339≤N) (hi : N≤399) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (bad : B N<F.card) (root : Shared F c (topSize N)) :
    Facing N F c := by
  have few := (count (by omega) hi hc law bad root).1
  have many := progressions (by omega) hi hc law bad root
  have pos := Nat.mul_pos (by omega : 0<N) (by omega : 0<N-275)
  refine orient_with (by omega) hc law bad few (Finset.card_pos.mp (by omega))
    (checks N lo hi) ?_
  intro P hp k hk sk
  obtain ⟨mem,out⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  have up : k≤11 := by
    by_contra! no
    have := (Nat.mul_le_mul_right (P.card-1) no).trans sk
    exact out (retained lo hi law bad root P mem (by omega))
  exact penalty (by omega) hk up sk (f:=36) (by interval_cases k <;> decide)

end JSP233.GradeBelow

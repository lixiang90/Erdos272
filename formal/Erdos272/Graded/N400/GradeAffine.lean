module

public import Erdos272.Graded.N400.GradeSeed

@[expose] public section
namespace JSP233.GradeSeed
open StarCompletion PrivatePairExistence
open GradeWindow (cutoff reach transversal)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

theorem chunk (k : ℕ) {f : ℕ → Bool} {a b : ℕ}
    (head : (List.range' a k).all f=true)
    (tail : (List.range' (a+k) b).all f=true) : (List.range' a (b+k)).all f=true := by
  rw [Nat.add_comm b k,←List.range'_append_1,List.all_append,head,tail]; rfl

/-- A uniform choice of the shadow multiplier works on the full window. -/
def limit (n : ℕ) := 3*n+1264

theorem start {n : ℕ} (lo : 400≤n) (hi : n≤698) :
    valid n (n/11) (73*n/100) (limit n+1) := by
  have tab : (List.range' 400 299).all (fun k => decide
      (valid k (k/11) (73*k/100) (limit k+1)))=true := by
    iterate 14 (apply chunk 20; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tab n (List.mem_range'_1.mpr (by omega)))

theorem affine {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} (lo : 400≤N) (hi : N≤696)
    (hc : c∈Ground N) (law : Legal (Ground N) F) (bad : B N<F.card)
    (root : ∀ S∈F,S.card≤cutoff N → c∈S) :
    ((CrookedMembers F).filter fun S => c∉S).card≤limit N := by
  apply Nat.le_of_lt_succ
  apply count lo (by omega) hc law bad.le root (start lo (by omega)) (by omega) (by omega)
  intro S h miss
  have := transversal lo hi law bad root S (Finset.mem_filter.mpr ⟨h,miss⟩)
  unfold reach at this
  omega

end JSP233.GradeSeed

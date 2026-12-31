module

public import Erdos272.Graded.N365.GradeBelowSmallRows
public import Erdos272.Graded.N365.GradeBelowLargeRows

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39
open GradeRange (chunk)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

def tailCap (n : ℕ) := (if n<310 then 83 else if n<339 then 80 else if n<354 then 72
  else if n<370 then 68 else if n<380 then 65 else 64)*n/10

variable {N l : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

private theorem tail_paid (lo : 290≤N) (hi : N≤399) :
    0<tailCap N ∧ tailCap N≤cap N ∧ GradeSeed.valid N 36 (3*N/4) (tailCap N) := by
  have ok : (List.range' 290 110).all (fun n => decide
      (0<tailCap n ∧ tailCap n≤cap n ∧ GradeSeed.valid n 36 (3*n/4) (tailCap n)))=true := by
    iterate 10 (apply chunk 10; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨lo,by omega⟩))

private theorem rates (left : 25≤l) (right : l<36) : Short l := by
  interval_cases l
  · exact short25
  · exact short26
  · exact short27
  · exact short28
  · exact short29
  · exact short30
  · exact short31
  · exact short32
  · exact short33
  · exact short34
  · exact short35

/-- Linear bounds for the crooked sets missing a root of the short prefix.
The second bound applies if there are no such sets below size 36. -/
theorem count (lo : 290≤N) (hi : N≤399) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F c (topSize N)) :
    (omitted F c).card<cap N ∧
      ((∀ S∈omitted F c,36≤S.card) → (omitted F c).card<tailCap N) := by
  obtain ⟨pos,le,paid⟩ := tail_paid lo hi
  rcases (omitted F c).eq_empty_or_nonempty with emp|ne
  · rw [emp,Finset.card_empty]
    exact ⟨pos.trans_le le,fun _ => pos⟩
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image _ Finset.card ne
  have small (S) (hs : S∈F) (sz : S.card≤4) : c∈S := small_root lo hi law bad root S hs (by omega)
  by_cases size : 36≤T.card
  · have bound := long_bound lo hi hc law bad small ht least le_rfl size paid
    exact ⟨bound.trans_le le,fun _ => bound⟩
  obtain ⟨mem,out⟩ := Finset.mem_filter.mp ht
  have minT : topSize N<T.card := lt_of_not_ge fun sm => out (root T mem sm)
  have low : 25≤T.card := by unfold topSize at minT; split_ifs at minT <;> omega
  exact ⟨rates low (lt_of_not_ge size) lo hi minT law bad small ht rfl least,
    fun big => False.elim (size (big T ht))⟩

end JSP233.GradeBelow

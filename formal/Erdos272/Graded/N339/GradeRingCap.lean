module

public import Erdos272.Graded.N339.GradeRingBill
public import Erdos272.Graded.N365.GradeBelowCount

@[expose] public section
namespace JSP233.GradeRing
open StarCompletion PrivatePairExistence SparseSmall39 GradeBelow
open GradeRange (chunk)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {n l : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

private theorem tested (lo : 339≤n) (hi : n≤364) (ll : 31≤l) (lh : l≤35) :
    fits n l (78*n/100) (price l) l 4 (75*n/10)=true := by
  have ok : (List.range' 339 26).all (fun n => (List.range' 31 5).all (fun l =>
      fits n l (78*n/100) (price l) l 4 (75*n/10)))=true := by
    iterate 12 (apply chunk 2; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp ok n
    (List.mem_range'_1.mpr ⟨lo,by omega⟩)) l (List.mem_range'_1.mpr ⟨ll,by omega⟩)

/-- Apply the sharper price only if there is a short crooked avoider.
Otherwise the quadratic estimate already suffices. -/
theorem linear (lo : 339≤n) (hi : n≤364) (hc : c∈Ground n) (law : Legal (Ground n) F)
    (bad : B n<F.card) (root : Shared F c (topSize n)) : (omitted F c).card<75*n/10 := by
  rcases (omitted F c).eq_empty_or_nonempty with empty|ne
  · rw [empty,Finset.card_empty]
    omega
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image _ Finset.card ne
  by_cases long : 36≤T.card
  · have bound := (count (by omega) (by omega) hc law bad root).2
      (fun S hs => long.trans (least S hs))
    unfold tailCap at bound
    split_ifs at bound <;> omega
  obtain ⟨mem,out⟩ := Finset.mem_filter.mp ht
  have minT : topSize n<T.card := lt_of_not_ge fun sm => out (root T mem sm)
  have low : 31≤T.card := by unfold topSize at minT; split_ifs at minT <;> omega
  have small (S) (hs : S∈F) (sz : S.card≤4) : c∈S :=
    small_root (by omega) (by omega) law bad root S hs (by omega)
  exact charge (by omega) (by omega) law bad small (Finset.mem_filter.mp mem).1 out
    le_rfl (by omega) (by omega) least (tested lo hi low (by omega))

end JSP233.GradeRing

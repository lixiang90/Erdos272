module

public import Erdos272.Graded.N339.GradeGaps8
public import Erdos272.Graded.N339.GradeGapsLast8
import all Erdos272.Graded.N400.GradeRelay

@[expose] public section
namespace JSP233.GradeGapsBand
open StarCompletion GradeBelow GradeWindow GradeMass GradeBlock FirstSparseCut20258
open Density41 PrivatePairExistence
open scoped Classical
set_option autoImplicit false

/-- Price the eighth layer at length nine if it has at most 64 members.
Otherwise two intersecting rows bound the full mass at length eight. -/
theorem eight {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 318≤N) (hi : N≤353) (law : Legal (Ground N) F)
    (over : B N<F.card) (cut : Cut N F 8 c T) : False := by
  obtain ⟨P,hp,len,least⟩ := shortest (by omega) (by omega) law over cut (by omega)
  have bad := GradeArcs.eligible (m:=8) (by omega) (by omega) law over
  obtain ⟨v,lv,vm,frame⟩ := GradeRelay.first (r:=7) (by omega) law cut (by decide) (by decide)
  by_cases short : P.card≤7
  · exact seven lo hi law bad cut hp len short least lv vm vm frame
  have top := (least T (actual_sparse_membership.mp cut.omitter).1).trans cut.size.le
  have full (S) (h : S∈F) := (show 8≤P.card by omega).trans (least S h)
  have empty : (before F 8).card≤0 := by
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun S hs =>
      (Finset.mem_filter.mp hs).2.not_ge
        (full S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1))]
  rcases le_or_gt (before F (8+1)).card (8*8) with few|many
  · have tar := GradeOmit.tariff (m:=8) (show N≤720 by omega)
    have cost := tar.simple law cut hp (by omega) le_rfl top
    rw [show P.card=8 by omega] at cost
    exact sparse lo hi law bad cut full _ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨cost,few,empty⟩
  have hit : meets (before F (8+1)) T := fun _ hs =>
    meets_of_mem law (actual_sparse_membership.mp cut.omitter).1
      (Finset.card_pos.mp (by rw [cut.size]; decide)) _ (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have cost := crowded_mass (by omega) law cut (by decide) le_rfl hit (by rwa [cut.size])
  exact crowded lo hi law bad cut full _ List.mem_cons_self ⟨cost,empty,empty⟩

end JSP233.GradeGapsBand

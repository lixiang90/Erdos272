module

public import Erdos272.Graded.N310.GradeQuadEnd8
public import Erdos272.Graded.N310.GradeQuadLater9
public import Erdos272.Graded.N310.GradePeakFront8
import all Erdos272.Graded.N400.GradeRelay

@[expose] public section
namespace JSP233.GradeQuadRun
open StarCompletion GradeBelow GradeWindow GradeMass GradeBlock FirstSparseCut20258
open Density41 PrivatePairExistence GradePivot
open scoped Classical
set_option autoImplicit false

theorem eight {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 290≤N) (hi : N≤317) (law : Legal (Ground N) F)
    (over : B N<F.card) (cut : Cut N F 8 c T) : False := by
  obtain ⟨P,hp,len,least⟩ := shortest (by omega) (by omega) law over cut (by omega)
  have bad := GradeArcs.eligible (m:=8) (by omega) (by omega) law over
  obtain ⟨v,lv,vm,frame⟩ := GradeRelay.first (r:=7) (by omega) law cut (by decide) (by decide)
  by_cases short : P.card≤7
  · exact front8 lo hi law bad cut hp len short least lv vm vm frame
  have top := (least T (actual_sparse_membership.mp cut.omitter).1).trans cut.size.le
  have full (S) (h : S∈F) := (show 8≤P.card by omega).trans (least S h)
  have empty : (before F 8).card≤0 := by
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun S hs =>
      (Finset.mem_filter.mp hs).2.not_ge
        (full S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1))]
  let H := (CrookedMembers F).filter fun S => S.card=8
  have quota : H.card≤smallLayer 8 N := by
    by_contra! big
    have cap := (GradeFour.dichotomy (by omega) (by decide) law cut
      (A:=H) (Finset.filter_subset _ _) (fun _ h => (Finset.mem_filter.mp h).2)).resolve_right big.not_ge
    have cap3 := (GradeTern.dichotomy (by omega) (by decide) law cut
      (A:=H) (Finset.filter_subset _ _) (fun _ h => (Finset.mem_filter.mp h).2)).resolve_right big.not_ge
    have none : (before F 7).card≤0 := le_trans (Finset.card_le_card (by
      intro S hs
      obtain ⟨i,j⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨i,by omega⟩)) empty
    exact end8 lo hi law bad cut (fun S h => by have := full S h;omega)
      _ List.mem_cons_self ⟨cap,cap3,empty.trans (Nat.zero_le _),none⟩
  have num : (before F (8+1)).card≤smallLayer 8 N := by
    refine le_trans (Finset.card_le_card ?_) quota
    intro S hs
    obtain ⟨i,j⟩ := Finset.mem_filter.mp hs
    have := full S (Finset.mem_filter.mp i).1
    exact Finset.mem_filter.mpr ⟨i,by omega⟩
  have eq : P.card=8 := by omega
  have bill := late9.last lo hi law bad cut full
  by_cases few : (before F (8+1)).card≤8*8
  · have a := GradeFour.plain hi law cut hp (Finset.card_pos.mp (by omega)) eq.le le_rfl (by omega)
    have b := GradeTern.plain (by omega) law cut hp (Finset.card_pos.mp (by omega)) eq.le le_rfl (by omega)
    exact bill _ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨a,b,few,empty⟩
  exact bill _ List.mem_cons_self
    ⟨GradeFour.crowded hi law cut (by omega) (by omega) (by omega),
     GradeTern.crowded (by omega) law cut (by omega) (by omega) (by omega),num,empty⟩

end JSP233.GradeQuadRun

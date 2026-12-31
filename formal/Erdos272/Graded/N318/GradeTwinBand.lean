module

public import Erdos272.Graded.N318.GradeThirdBand
public import Erdos272.Graded.N318.GradeChartRun
public import Erdos272.Graded.N318.GradeThirdEnd12
public import Erdos272.Graded.N318.GradeThirdLast13
public import Erdos272.Graded.N318.GradeTwinEnd13
public import Erdos272.Graded.N318.GradeTwinEarly12
public import Erdos272.Graded.N318.GradeTwinSmall12
public import Erdos272.Graded.N318.GradeTwinEarly13
public import Erdos272.Graded.N318.GradeTwinSmall13

@[expose] public section
namespace JSP233.GradeTwinRun
open StarCompletion GradeBelow FirstSparseCut20258 GradeTernRun
open GradeOmit (adjusted)
open GradeRange (ceilingZ)
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

private theorem compare (lo : 290≤N) (hi : N≤338) :
    GradeTrio.base N 13 12≤PrefixCost.ordinary (adjusted N 13) 13 12 ∧
    GradeTrio.height N 13 13≤ceilingZ (adjusted N 13) 13 13 ∧
    GradeTrio.base N 13 13≤PrefixCost.ordinary (adjusted N 13) 13 13 := by
  have tab : (List.range' 290 49).all (fun n => decide (
      GradeTrio.base n 13 12≤PrefixCost.ordinary (adjusted n 13) 13 12 ∧
      GradeTrio.height n 13 13≤ceilingZ (adjusted n 13) 13 13 ∧
      GradeTrio.base n 13 13≤PrefixCost.ordinary (adjusted n 13) 13 13))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩))

theorem previous {a b : ℕ} (lo : 290≤a) (hi : b≤338) (h : GradeTier.Later a b 13) :
    GradeTern.Later a b 13 := by
  constructor
  · intro N F c T l u law bad cut least x hx caps
    simp [GradeTern.short] at hx
    subst x
    exact h.penult l u law bad cut least _ List.mem_cons_self
      ⟨caps.1.trans (compare (lo.trans l) (u.trans hi)).1,caps.2.2⟩
  intro N F c T l u law bad cut least x hx caps
  simp [GradeTern.full] at hx
  rcases hx with rfl|rfl
  · exact h.last l u law bad cut least _ List.mem_cons_self
      ⟨caps.1.trans (compare (lo.trans l) (u.trans hi)).2.1,caps.2.2⟩
  exact h.last l u law bad cut least _ (List.mem_cons_of_mem _ List.mem_cons_self)
    ⟨caps.1.trans (compare (lo.trans l) (u.trans hi)).2.2,caps.2.2⟩

theorem twelve (lo : 318≤N) (hi : N≤338) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 12 c T) : False :=
  GradeTwin.exclude (by decide) (GradeTier.split small12 early12) end12 late13 lo hi law bad cut

theorem thirteen (lo : 318≤N) (hi : N≤338) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 13 c T) : False :=
  GradeTwin.exclude (by decide) (GradeTier.split small13 early13) end13
    (previous (by decide) le_rfl GradeBridgeRun.at14.previous) lo hi law bad cut

theorem upper (lo : 318≤N) (hi : N≤338) (law : Legal (Ground N) F) : F.card≤B N := by
  by_contra! bad
  rcases window (by omega) (by omega) law bad with ⟨d,hd,root,_⟩|⟨k,d,U,rem,sel⟩
  · exact GradeChart.common (by omega) hi hd law bad root
  have cases := GradeTernRun.reduce (by omega) hi law bad rem sel
  unfold GradeTernRun.left at cases
  rw [ite_eq_right (by omega : ¬N<310),ite_eq_right (by omega : ¬N<318)] at cases
  have sparse := sel.sparse (by omega)
  rcases (show k=12 ∨ k=13 by omega) with rfl|rfl
  · exact twelve lo hi law bad sparse
  exact thirteen lo hi law bad sparse

end JSP233.GradeTwinRun

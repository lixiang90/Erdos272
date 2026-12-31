module

public import Erdos272.Graded.N400.GradeTier
public import Erdos272.Graded.N400.GradeStairs

@[expose] public section
namespace JSP233.GradeTake
open GradeTier StarCompletion FirstSparseCut20258
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- At the two lowest cuts half the weight pays for one marked
point and half for the truncated defect. One group of lengths suffices. -/
theorem front7 : Early 400 698 7 6 7 :=
  GradeOmit.stop true (s:=38) (k:=7) (h:=1480) (ρ:=0)
    [mark 226 1 740,pin 225 5 740] []
    [740,740,740,740] [7] []
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 99 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem front8 : Early 400 698 8 6 8 :=
  GradeOmit.stop true (s:=38) (k:=8) (h:=680) (ρ:=0)
    [mark 226 1 340,pin 225 5 340] []
    [340,340,340,340,340] [8] []
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 99 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

variable {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem cut7 (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 7 c T) : False :=
  GradeTier.window (by decide) front7 (by omega) lo hi law bad cut

theorem cut8 (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 8 c T) : False :=
  GradeTier.window (by decide) front8 (by omega) lo hi law bad cut

end JSP233.GradeTake

namespace JSP233.GradeRange

theorem stop7 : Stop 400 696 7 3 := by
  intro N F c T lo hi law bad cut _
  exact GradeTake.cut7 lo (by omega) law bad cut
theorem stop8 : Stop 400 696 8 3 := by
  intro N F c T lo hi law bad cut _
  exact GradeTake.cut8 lo (by omega) law bad cut

end JSP233.GradeRange

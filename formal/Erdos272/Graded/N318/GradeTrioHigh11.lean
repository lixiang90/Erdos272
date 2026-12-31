module

public import Erdos272.Graded.N318.GradeTrioProbe
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeTrioRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem early11 : Early 318 338 11 10 11 :=
  GradeTrio.stop (E:=8) (s:=32) (k:=10) (h:=458) (ρ:=⟨24,3,5⟩)
    [mark 226 1 139,mark 9 2 4,mark 10 2 4,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 5,
     pin 225 5 128]
    [mark 226 1 89,mark 9 2 5]
    [139,298,316,320,324,326,328,329] [7,8,9] [7,8,9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 20 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTrioRun

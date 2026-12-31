module

public import Erdos272.Graded.N310.GradeQuadLimit
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeQuadRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem late13 : GradeQuad.Later 310 317 12 :=
  GradeQuad.lift (levels:=[60,75,82,85,87,89,91,94]) (u3:=35) (u4:=41) (E:=10) (s:=28) (h:=354) (ρ:=⟨32,3,5⟩) (k:=12)
    [mark 226 1 93,mark 11 2 2,mark 12 2 6,mark 13 2 7,mark 14 2 7,
     mark 15 2 11,mark 16 2 7,mark 17 2 1]
    [mark 226 1 81,mark 11 2 10]
    [95,224,256,260,264,268,272,274,276,277] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 7 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeQuadRun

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

theorem late14 : GradeQuad.Later 290 317 13 :=
  GradeQuad.lift (levels:=[60,75,82,85,87,89,91,94]) (u3:=14) (u4:=38) (E:=10) (s:=28) (h:=298) (ρ:=⟨31,3,5⟩) (k:=13)
    [mark 226 1 55,mark 14 2 5,mark 15 2 11,mark 16 2 5]
    [mark 226 1 85,mark 12 2 5,mark 13 2 7,mark 14 2 2]
    [65,178,202,224,228,232,236,240,242,244,245] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 27 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeQuadRun

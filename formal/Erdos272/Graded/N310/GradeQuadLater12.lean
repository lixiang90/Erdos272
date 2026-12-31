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

theorem late12 : GradeQuad.Later 310 317 11 :=
  GradeQuad.lift (levels:=[60,75,82,85,87,89,91,94]) (u3:=49) (u4:=38) (E:=9) (s:=28) (h:=361) (ρ:=⟨28,3,5⟩) (k:=11)
    [mark 226 1 117,mark 10 2 5,mark 11 2 11,mark 12 2 5,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 3]
    [mark 226 1 60,mark 10 2 1]
    [120,238,256,260,264,268,270,272,273] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 7 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeQuadRun

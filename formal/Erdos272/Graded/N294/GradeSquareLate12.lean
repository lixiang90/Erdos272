module

public import Erdos272.Graded.N294.GradeSquareLate
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeSquareRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem late12 : GradeQuad.Later 290 309 11 :=
  GradePeak.Panel.lift (levels:=[60,78,85,91]) (u3:=43) (u4:=44) (E:=9) (s:=28) (h:=361) (ρ:=⟨28,3,5⟩) (k:=11)
    [mark 226 1 108,mark 10 2 2,mark 11 2 11,mark 12 2 5,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 3]
    [mark 226 1 69,mark 10 2 4]
    [111,235,256,260,264,268,270,272,273] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 19 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSquareRun

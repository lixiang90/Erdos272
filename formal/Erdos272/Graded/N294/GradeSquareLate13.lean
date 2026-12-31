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

theorem late13 : GradeQuad.Later 290 309 12 :=
  GradePeak.Panel.lift (levels:=[60,78,87]) (u3:=16) (u4:=52) (E:=10) (s:=28) (h:=331) (ρ:=⟨31,3,5⟩) (k:=12)
    [mark 226 1 82,mark 12 2 4,mark 13 2 7,mark 14 2 7,mark 15 2 11,
     mark 16 2 5]
    [mark 226 1 80,mark 11 2 11,mark 12 2 2]
    [82,206,241,245,249,253,257,259,261,262] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 19 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSquareRun

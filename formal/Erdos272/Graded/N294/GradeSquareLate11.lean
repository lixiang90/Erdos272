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

theorem late11 : GradeQuad.Later 290 309 10 :=
  GradePeak.Panel.lift (levels:=[60,83,95]) (u3:=92) (u4:=21) (E:=8) (s:=28) (h:=411) (ρ:=⟨21,3,5⟩) (k:=10)
    [mark 226 1 148,mark 9 2 9,mark 10 2 3,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 5]
    [mark 226 1 56]
    [148,271,284,288,292,294,296,297] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 19 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSquareRun

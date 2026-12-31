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

theorem small11 : Early 290 309 11 6 9 :=
  GradePeak.Panel.stop (levels:=[60,81,87,91,95]) (u3:=92) (u4:=20) (E:=8) (s:=28) (k:=9) (h:=407) (ρ:=⟨21,3,5⟩)
    [mark 226 1 153,mark 9 2 9,mark 10 2 3,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 4]
    [mark 226 1 49]
    [153,219,281,285,289,291,293,294] [5,7,9] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 19 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSquareRun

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

theorem left13 : Early 290 309 13 6 9 :=
  GradePeak.Panel.stop (levels:=[60,85,91,95]) (u3:=16) (u4:=68) (E:=11) (s:=28) (k:=9) (h:=321) (ρ:=⟨37,3,5⟩)
    [mark 226 1 105,mark 11 2 11,mark 12 2 9,mark 13 2 5,mark 18 3 1]
    [mark 226 1 52]
    [105,153,163,167,223,227,231,233,235,236] [5,7,11] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 19 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSquareRun

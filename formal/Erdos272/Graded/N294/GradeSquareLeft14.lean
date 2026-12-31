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

theorem left14 : Early 290 309 14 6 10 :=
  GradePeak.Panel.stop (levels:=[60,85,93]) (u3:=6) (u4:=48) (E:=10) (s:=28) (k:=10) (h:=308) (ρ:=⟨35,3,5⟩)
    [mark 226 1 112,mark 12 2 7,mark 13 2 7,mark 14 2 7,mark 15 2 11,
     mark 16 2 6]
    [mark 226 1 35]
    [116,165,175,197,236,240,244,248,250,252,253] [7,12] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 19 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSquareRun

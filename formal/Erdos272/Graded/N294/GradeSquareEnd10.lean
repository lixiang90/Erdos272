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

theorem end10 : GradeQuad.Terminal 294 309 10 :=
  GradePeak.Panel.certify (levels:=[60,90,93,96,98]) (u3:=240) (u4:=55) (a:=294) (high:=309) (o:=10) (m:=9) (t:=9) (l:=10)
    (L:=GradeQuad.prices 10) (E:=7) (s:=35) (h:=930) (ρ:=⟨18,0,5⟩)
    [mark 226 1 356,mark 8 2 6,mark 9 2 9,mark 10 2 3,mark 11 2 12,
     mark 12 2 5,mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 16,mark 18 2 8,mark 19 2 11,mark 21 2 4,mark 22 2 9,
     mark 23 2 25,mark 24 2 4]
    [mark 226 1 109]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] 9 [355,615,625,629,631,633,634]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 15 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSquareRun

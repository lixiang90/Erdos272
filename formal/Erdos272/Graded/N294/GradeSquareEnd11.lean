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

theorem end11 : GradeQuad.Terminal 294 309 11 :=
  GradePeak.Panel.certify (levels:=[60,78,83,85,87,89,91,93,95]) (u3:=90) (u4:=29) (a:=294) (high:=309) (o:=11) (m:=10) (t:=10) (l:=11)
    (L:=GradeQuad.prices 11) (E:=8) (s:=28) (h:=429) (ρ:=⟨21,3,5⟩)
    [mark 226 1 143,mark 9 2 9,mark 10 2 3,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 1]
    [mark 226 1 70]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 10 [143,283,296,300,304,306,308,309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 15 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSquareRun

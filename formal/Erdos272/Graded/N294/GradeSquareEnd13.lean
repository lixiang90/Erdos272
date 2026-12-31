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

theorem end13 : GradeQuad.Terminal 294 309 13 :=
  GradePeak.Panel.certify (levels:=[60,78,85,89]) (u3:=21) (u4:=49) (a:=294) (high:=309) (o:=13) (m:=12) (t:=12) (l:=13)
    (L:=GradeQuad.prices 13) (E:=10) (s:=28) (h:=337) (ρ:=⟨31,3,5⟩)
    [mark 226 1 97,mark 11 2 5,mark 12 2 6,mark 13 2 7,mark 14 2 7,
     mark 15 2 11,mark 16 2 6]
    [mark 226 1 68,mark 11 2 6]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 12 [98,217,245,249,253,257,261,263,265,266]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 15 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSquareRun

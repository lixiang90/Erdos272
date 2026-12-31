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

theorem end12 : GradeQuad.Terminal 294 309 12 :=
  GradePeak.Panel.certify (levels:=[60,72,81,85,87,89,93]) (u3:=47) (u4:=41) (a:=294) (high:=309) (o:=12) (m:=11) (t:=11) (l:=12)
    (L:=GradeQuad.prices 12) (E:=9) (s:=28) (h:=365) (ρ:=⟨29,3,5⟩)
    [mark 226 1 120,mark 10 2 6,mark 11 2 12,mark 12 2 5,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 3]
    [mark 226 1 60]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 11 [122,242,259,263,267,271,273,275,276]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 15 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSquareRun

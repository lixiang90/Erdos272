module

public import Erdos272.Graded.N310.GradeQuadLimit
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeQuadRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem end12 : GradeQuad.Terminal 310 317 12 :=
  GradeQuad.certify (levels:=[60,75,82,85,87,89,91,94]) (u3:=49) (u4:=36) (a:=310) (high:=317) (o:=12) (m:=11) (t:=11) (l:=12)
    (L:=GradeQuad.prices 12) (E:=9) (s:=28) (h:=355) (ρ:=⟨28,3,5⟩)
    [mark 226 1 120,mark 10 2 6,mark 11 2 11,mark 12 2 5,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 2]
    [mark 226 1 54]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 11 [123,235,252,256,260,264,266,268,269]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 7 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeQuadRun

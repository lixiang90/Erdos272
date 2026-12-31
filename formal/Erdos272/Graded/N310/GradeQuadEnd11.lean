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

theorem end11 : GradeQuad.Terminal 310 317 11 :=
  GradeQuad.certify (levels:=[60,75,82,85,87,89,91,94]) (u3:=86) (u4:=31) (a:=310) (high:=317) (o:=11) (m:=10) (t:=10) (l:=11)
    (L:=GradeQuad.prices 11) (E:=8) (s:=28) (h:=423) (ρ:=⟨21,3,5⟩)
    [mark 226 1 144,mark 9 2 9,mark 10 2 3,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7]
    [mark 226 1 66]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 10 [144,279,292,296,300,302,304,305]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 7 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeQuadRun

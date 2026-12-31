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

theorem end13 : GradeQuad.Terminal 310 317 13 :=
  GradeQuad.certify (levels:=[60,75,82,85,87,89,91,94]) (u3:=25) (u4:=43) (a:=310) (high:=317) (o:=13) (m:=12) (t:=12) (l:=13)
    (L:=GradeQuad.prices 13) (E:=10) (s:=27) (h:=331) (ρ:=⟨31,3,5⟩)
    [mark 226 1 98,mark 11 2 7,mark 12 2 6,mark 13 2 7,mark 14 2 7,
     mark 15 2 11,mark 16 2 5]
    [mark 226 1 64,mark 11 2 4]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 12 [100,215,241,245,249,253,257,259,261,262]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 7 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeQuadRun

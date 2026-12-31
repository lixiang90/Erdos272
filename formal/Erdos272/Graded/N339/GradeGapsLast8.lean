module

public import Erdos272.Graded.N339.GradeGapsCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeGapsBand
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem sparse : GradeOmit.Band 318 353 8 8 9 (full 8) 8 :=
  GradeGaps.certify (a:=318) (high:=353) (o:=8) (m:=8) (t:=8) (l:=9)
    (L:=full 8) (E:=7) (s:=28) (h:=607) (ρ:=⟨12,0,4⟩)
    [mark 226 1 299,mark 7 2 6,mark 8 2 6,mark 9 2 10,mark 10 2 3,
     mark 11 2 3,pin 225 5 259]
    []
    [6,7,8,9,10,11,12] 9 [300,338,342,344,346,347]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 17 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeGapsBand

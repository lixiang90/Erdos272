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

theorem seven : GradeOmit.Front true 318 353 8 7 7 8 7 :=
  GradeGaps.stop (E:=6) (s:=36) (k:=8) (h:=512) (ρ:=⟨10,0,4⟩)
    [mark 226 1 249,pin 225 5 243]
    []
    [255,263,265,267,268] [5,6,7] [5,6,7,8]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 11 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem crowded : GradeOmit.Band 318 353 8 8 8
    (fun n => [⟨GradeBelow.denseCost n 8 8,0,0⟩]) :=
  GradeGaps.certify (o:=8) (L:=fun n => [⟨GradeBelow.denseCost n 8 8,0,0⟩])
    (E:=6) (s:=36) (h:=512) (ρ:=⟨10,0,4⟩)
    [mark 226 1 249,pin 225 5 243] [] [5,6,7,8] 8 []
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 4; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeGapsBand

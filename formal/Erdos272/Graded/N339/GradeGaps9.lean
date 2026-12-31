module

public import Erdos272.Graded.N339.GradeGapsCert

@[expose] public section
namespace JSP233.GradeGapsBand
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem front9 : Early 339 353 9 6 9 ∧ Middle 339 353 9 :=
  GradeGaps.step (E:=7) (s:=34) (k:=9) (h:=1384) (ρ:=⟨14,0,5⟩)
    [mark 226 1 691,mark 7 2 6,mark 8 2 6,mark 9 2 9,mark 10 2 3,
     mark 11 2 12,mark 12 2 5,mark 13 2 7,mark 14 2 7,mark 15 2 11,
     mark 16 2 7,mark 17 2 16,mark 18 2 8,mark 19 2 11,mark 20 2 2,
     mark 21 2 4,mark 22 2 9,mark 23 2 25,mark 24 2 4,mark 25 2 14,
     pin 225 5 508]
    [mark 226 1 1]
    [690,866,870,872,874,875] [6,7] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeGapsBand

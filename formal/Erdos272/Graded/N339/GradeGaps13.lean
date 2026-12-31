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

theorem small13 : Early 347 353 13 6 11 :=
  GradeGaps.stop (E:=9) (s:=32) (k:=11) (h:=408) (ρ:=⟨27,0,5⟩)
    [mark 226 1 105,mark 13 2 2,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 16,mark 18 2 5,mark 12 3 10,pin 225 5 86]
    [mark 226 1 90,mark 11 2 6,mark 13 2 5]
    [110,167,276,304,308,312,316,318,320,321] [7,8,9,11] [8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 6 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at13 : Adjacent 347 353 12 12 :=
  GradeGaps.adjacent (E:=10) (s:=32) (k:=12) (h:=411) (ρ:=⟨35,3,5⟩)
    [mark 226 1 105,mark 14 2 3,mark 15 2 11,mark 16 2 7,mark 17 2 16,
     mark 18 2 8,mark 11 3 11,mark 12 3 2,mark 12 3 4,pin 225 5 80]
    [mark 226 1 98,mark 12 2 2,mark 13 2 7,mark 14 2 4]
    [104,257,309,313,317,321,325,327,329,330] [8,10,11] [8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 6 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeGapsBand

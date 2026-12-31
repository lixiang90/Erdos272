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

theorem small11 : Early 339 353 11 6 9 :=
  GradeGaps.stop (E:=9) (s:=27) (k:=9) (h:=453) (ρ:=⟨24,0,5⟩)
    [mark 226 1 151,mark 9 2 9,mark 10 2 6,mark 11 2 11,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 4,pin 225 5 134]
    [mark 226 1 73]
    [151,228,305,309,313,315,317,318] [5,7,9] [7,8,9,10,11,12,13,14,15,16,17]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem early11 : Early 339 353 11 10 11 :=
  GradeGaps.stop (E:=8) (s:=35) (k:=10) (h:=461) (ρ:=⟨21,0,5⟩)
    [mark 226 1 145,mark 9 2 7,mark 10 2 4,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 6,
     pin 225 5 130]
    [mark 226 1 83,mark 9 2 2]
    [145,302,317,321,325,327,329,330] [7,8,9] [7,8,9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeGapsBand

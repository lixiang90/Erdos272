module

public import Erdos272.Graded.N400.GradeSeries

@[expose] public section
namespace JSP233.GradeTake
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem front9 : Early 394 698 9 6 9 ∧ Middle 394 698 9 :=
  step (s:=34) (k:=9) (h:=1522) (ρ:=0)
    [mark 226 1 760,mark 7 2 6,mark 16 2 66,mark 25 2 96,pin 225 5 582]
    []
    [758,930,934,936,938,939] [7] [6,7,16,25]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 101 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

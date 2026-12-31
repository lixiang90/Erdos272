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

theorem at17 : Adjacent 394 499 16 6 :=
  adjacent (s:=20) (k:=14) (h:=450) (ρ:=0)
    [mark 226 1 98,mark 21 2 8,mark 27 2 36,mark 20 3 30,mark 19 4 2,pin 225 5 57]
    [mark 226 1 115,mark 21 2 26]
    [112,176,200,322,359,362,371,375,379,383,387,389,391,392] [7,10,13,15] [11,12,13,14,15,19,21,27]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

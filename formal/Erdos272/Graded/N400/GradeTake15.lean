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

theorem small15 : Early 394 499 15 6 13 :=
  GradeOmit.stop true (s:=18) (k:=12) (h:=498) (ρ:=0)
    [mark 226 1 125,mark 23 2 47,mark 17 3 30,pin 225 5 87]
    [mark 226 1 124,mark 13 2 5,mark 18 2 21,mark 23 2 7]
    [127,187,220,347,389,393,397,401,405,407,409,410] [7,9,10,11,13] [10,11,12,13,17,18,23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at15 : Adjacent 394 499 14 14 :=
  adjacent (s:=16) (k:=14) (h:=474) (ρ:=0)
    [mark 226 1 98,mark 18 2 23,mark 23 2 24,mark 17 3 23,pin 225 5 81]
    [mark 226 1 134,mark 23 2 29,mark 17 3 5]
    [105,291,354,362,371,375,379,383,387,389,391,392] [9,11,12,13] [10,11,12,13,17,18,23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

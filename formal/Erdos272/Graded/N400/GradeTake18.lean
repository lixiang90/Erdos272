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

theorem at18 : Adjacent 394 499 17 6 :=
  adjacent (s:=18) (k:=15) (h:=420) (ρ:=0)
    [mark 226 1 155,mark 22 2 32,mark 28 2 27,mark 21 3 30,pin 225 5 42]
    [mark 226 1 48,mark 22 2 2]
    [161,234,271,326,333,344,347,356,360,364,368,372,374,376,377] [9,16] [11,13,14,15,16,21,22,28]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

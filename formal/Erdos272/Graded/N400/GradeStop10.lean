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

theorem at10 : Adjacent 394 698 9 6 :=
  adjacent (s:=26) (k:=9) (h:=1518) (ρ:=0)
    [mark 226 1 126,mark 8 2 6,mark 17 2 77,mark 26 2 101,mark 35 2 63,pin 225 5 495]
    [mark 226 1 634]
    [506,1009,1013,1017,1019,1021,1022] [5,6,7,8] [6,7,8,17,26,35]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 101 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

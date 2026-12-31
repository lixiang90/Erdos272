module

public import Erdos272.Graded.N400.GradeSeries

@[expose] public section
namespace JSP233.GradeSeries
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem at13 : Adjacent 500 698 12 6 :=
  adjacent (s:=22) (k:=10) (h:=1107) (ρ:=0)
    [mark 226 1 366,mark 20 2 9,mark 29 2 135,mark 38 2 37,mark 19 3 83,pin 225 5 254]
    [mark 226 1 187]
    [368,553,644,835,839,843,847,849,851,852] [9,11] [8,9,10,11,19,20,29,38]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 66 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSeries

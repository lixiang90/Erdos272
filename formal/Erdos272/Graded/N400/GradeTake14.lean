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

theorem at14 : Adjacent 394 499 13 13 :=
  adjacent (s:=18) (k:=13) (h:=510) (ρ:=0)
    [mark 226 1 128,mark 16 2 7,mark 20 2 16,mark 22 2 13,mark 24 2 17,mark 13 3 10,
   mark 15 3 20,mark 17 3 6,pin 225 5 97]
    [mark 226 1 127,mark 18 2 18,mark 20 2 4]
    [130,321,382,391,395,399,403,407,409,411,412] [8,10,11,12] [9,10,11,12,13,15,16,17,18,20,22,24]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

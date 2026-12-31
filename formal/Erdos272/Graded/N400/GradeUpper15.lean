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

theorem at15 : Adjacent 500 698 14 6 :=
  adjacent (s:=23) (k:=12) (h:=726) (ρ:=0)
    [mark 226 1 203,mark 21 2 13,mark 29 2 87,mark 20 3 49,pin 225 5 144]
    [mark 226 1 155,mark 21 2 18]
    [210,331,375,533,560,564,568,572,576,578,580,581] [9,12,13] [10,11,12,13,20,21,29]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 99 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSeries

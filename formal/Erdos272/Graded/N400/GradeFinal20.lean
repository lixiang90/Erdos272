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

theorem at21 : Adjacent 394 698 20 6 :=
  adjacent (s:=28) (k:=21) (h:=496) (ρ:=0)
    [mark 226 1 238,mark 22 2 9,mark 25 2 31,mark 28 2 35,mark 21 3 15,
     mark 24 3 11,mark 20 4 9,mark 23 4 8,pin 225 5 23] []
    [247,330,372,395,409,416,423,428,439,442,451,455,459,463,467,469,471,472] [4,8,14,21]
    [12,13,14,15,16,17,18,19,20,21,22,23,25,28]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 101 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem last20 : Later 394 698 20 := at21.previous

end JSP233.GradeSeries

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

theorem at14 : Adjacent 500 698 13 6 :=
  adjacent (s:=24) (k:=11) (h:=798) (ρ:=0)
    [mark 226 1 264,mark 20 2 18,mark 28 2 105,mark 19 3 60,pin 225 5 169]
    [mark 226 1 132]
    [269,403,466,607,611,615,619,623,625,627,628] [9,12] [9,10,11,12,19,20,28]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 66 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSeries

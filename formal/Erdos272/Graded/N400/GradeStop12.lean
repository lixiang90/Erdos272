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

theorem at12 : Adjacent 500 698 11 6 :=
  adjacent (s:=24) (k:=9) (h:=1173) (ρ:=0)
    [mark 226 1 444,mark 10 2 1,mark 19 2 33,mark 28 2 111,mark 37 2 42,mark 18 3 52,
   pin 225 5 315]
    [mark 226 1 142]
    [446,642,698,844,848,852,854,856,857] [8,10] [8,9,10,18,19,28,37]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 66 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSeries

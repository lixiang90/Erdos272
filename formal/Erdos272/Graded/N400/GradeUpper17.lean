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

theorem at17 : Adjacent 500 698 16 6 :=
  adjacent (s:=27) (k:=14) (h:=645) (ρ:=1)
    [mark 226 1 144,mark 23 2 5,mark 31 2 68,mark 22 3 46,mark 21 4 15,pin 225 5 93]
    [mark 226 1 165,mark 23 2 30]
    [159,265,305,477,518,521,530,534,538,542,546,548,550,551] [8,9,11,13,14,15] [10,11,12,13,14,15,21,23,31]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 99 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeSeries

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

theorem at11 : Adjacent 394 698 10 6 :=
  adjacent (s:=40) (k:=9) (h:=762) (ρ:=0)
    [mark 226 1 308,mark 9 2 7,mark 18 2 77,mark 27 2 37,pin 225 5 237]
    [mark 226 1 72]
    [310,435,511,515,519,521,523,524] [7,8,9] [7,8,9,18,27]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 101 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

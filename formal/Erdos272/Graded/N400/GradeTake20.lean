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

theorem at20 : Adjacent 394 499 19 6 :=
  adjacent (s:=21) (k:=17) (h:=390) (ρ:=0)
    [mark 226 1 187,mark 24 2 45,mark 30 2 4,mark 23 3 25,pin 225 5 21]
    []
    [195,260,291,305,312,319,324,335,338,347,351,355,359,363,365,367,368] [18] [12,14,15,16,17,18,23,24,30]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

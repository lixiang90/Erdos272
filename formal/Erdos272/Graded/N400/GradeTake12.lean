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

theorem at12 : Adjacent 394 499 11 6 :=
  adjacent (s:=22) (k:=11) (h:=555) (ρ:=0)
    [mark 226 1 192,mark 10 2 1,mark 15 2 30,mark 20 2 51,mark 25 2 2,mark 14 3 13,
   pin 225 5 148]
    [mark 226 1 85]
    [194,372,389,393,397,401,403,405,406] [6,8,9,10] [8,9,10,14,15,20,25]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

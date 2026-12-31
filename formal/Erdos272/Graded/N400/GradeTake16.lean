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

theorem at16 : Adjacent 394 499 15 6 :=
  adjacent (s:=21) (k:=13) (h:=476) (ρ:=0)
    [mark 226 1 115,mark 20 2 5,mark 26 2 48,mark 19 3 36,mark 18 4 2,pin 225 5 67]
    [mark 226 1 118,mark 20 2 21]
    [122,202,229,354,378,387,391,395,399,403,405,407,408] [7,10,13,14] [10,11,12,13,14,18,20,26]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

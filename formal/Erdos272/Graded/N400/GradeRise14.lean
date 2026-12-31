module

public import Erdos272.Graded.N400.GradeTier

@[expose] public section
namespace JSP233.GradeTake
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem small14 : Early 394 499 14 6 12 :=
  GradeOmit.stop true (s:=20) (k:=11) (h:=558) (ρ:=0)
    [mark 226 1 151,mark 20 2 16,mark 22 2 14,mark 24 2 29,mark 13 3 9,mark 15 3 21,
   mark 17 3 10,pin 225 5 109]
    [mark 226 1 127,mark 16 2 6,mark 18 2 14,mark 20 2 4]
    [154,227,267,403,431,435,439,443,445,447,448] [6,8,9,10,11,12] [9,10,11,12,13,15,16,17,18,20,22,24]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

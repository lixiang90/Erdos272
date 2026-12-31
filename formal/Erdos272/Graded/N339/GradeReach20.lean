module

public import Erdos272.Graded.N365.GradeOrbitCert

@[expose] public section
namespace JSP233.GradeReach
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem at20 : Adjacent 290 364 19 6 :=
  GradeOrbit.adjacent (E:=11) (s:=16) (k:=19) (h:=248) (ρ:=32)
    [mark 226 1 114,pin 225 5 6]
    [mark 18 2 2]
    [108,124,132,146,158,170,182,192,211,220,224,228,232,236,238,240,241] [18] [13,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 37 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeReach

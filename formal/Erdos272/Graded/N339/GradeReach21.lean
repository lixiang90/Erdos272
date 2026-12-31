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

theorem at21 : Adjacent 290 364 20 6 :=
  GradeOrbit.adjacent (E:=11) (s:=16) (k:=20) (h:=256) (ρ:=32)
    [mark 226 1 98,pin 225 5 6]
    [mark 226 1 24]
    [86,118,134,140,154,166,178,190,200,219,228,232,236,240,244,246,248,249] [21] [14,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 37 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeReach

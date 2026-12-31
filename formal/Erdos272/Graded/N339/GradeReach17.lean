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

theorem at17 : Adjacent 290 364 16 6 :=
  GradeOrbit.adjacent (E:=12) (s:=14) (k:=16) (h:=274) (ρ:=45)
    [mark 226 1 127,mark 15 2 11,mark 16 2 7,mark 17 2 12,pin 225 5 19]
    []
    [127,171,183,195,221,224,233,237,241,245,249,251,253,254] [4,5,12,15] [10,11,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 37 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeReach

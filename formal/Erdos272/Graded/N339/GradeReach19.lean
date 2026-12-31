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

theorem at19 : Adjacent 290 364 18 6 :=
  GradeOrbit.adjacent (E:=14) (s:=16) (k:=18) (h:=251) (ρ:=59)
    [mark 226 1 111,pin 225 5 12]
    []
    [111,127,141,155,189,194,205,208,217,221,225,229,233,235,237,238] [17] [13,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 37 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeReach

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

theorem front22 : Early 290 325 22 6 22 ∧ Middle 290 325 22 :=
  GradeOrbit.step (E:=11) (s:=13) (k:=21) (h:=257) (ρ:=32)
    [mark 226 1 122,pin 225 5 5]
    [mark 226 1 2]
    [99,112,120,136,142,156,168,180,192,202,221,230,234,238,242,246,248,250,251] [22] [16,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 17 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeReach

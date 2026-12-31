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

theorem at18 : Adjacent 290 364 17 6 :=
  GradeOrbit.adjacent (E:=13) (s:=16) (k:=17) (h:=250) (ρ:=52)
    [mark 226 1 98,mark 16 2 2,mark 17 2 3,pin 225 5 12]
    [mark 226 1 12,mark 16 2 5]
    [104,135,154,166,193,204,207,216,220,224,228,232,234,236,237] [5,16] [11,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 37 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeReach

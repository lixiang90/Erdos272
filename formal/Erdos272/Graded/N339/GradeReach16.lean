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

theorem at16 : Adjacent 290 364 15 6 :=
  GradeOrbit.adjacent (E:=13) (s:=32) (k:=15) (h:=289) (ρ:=49)
    [mark 226 1 134,mark 14 2 10,mark 15 2 14,mark 16 2 7,mark 17 2 7,
     pin 225 5 29]
    []
    [138,188,215,226,229,238,242,246,250,254,256,258,259] [8,14] [10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 37 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeReach

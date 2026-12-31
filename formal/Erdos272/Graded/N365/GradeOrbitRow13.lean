module

public import Erdos272.Graded.N365.GradeOrbitCert

@[expose] public section
namespace JSP233.GradeOrbitBand
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem at13 : Adjacent 365 382 12 6 :=
  GradeOrbit.adjacent (E:=9) (s:=28) (k:=11) (h:=468) (ρ:=27)
    [mark 226 1 130,mark 16 2 14,mark 17 2 16,mark 19 2 15,mark 22 2 12,
     mark 11 3 11,mark 12 3 4,mark 13 3 7,pin 225 5 94]
    [mark 226 1 104,mark 14 2 10,mark 15 2 4]
    [127,194,328,356,360,364,368,370,372,373] [6,8,10,11] [8,9,10,11,12,13,14,15,16,17,18,19,20,22]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeOrbitBand

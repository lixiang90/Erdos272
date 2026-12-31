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

theorem at14 : Adjacent 365 382 13 6 :=
  GradeOrbit.adjacent (E:=9) (s:=20) (k:=12) (h:=411) (ρ:=24)
    [mark 226 1 114,mark 16 2 9,mark 17 2 16,mark 19 2 16,mark 21 2 4,
     mark 12 3 5,mark 13 3 7,mark 14 3 7,pin 225 5 74]
    [mark 226 1 91,mark 15 2 9]
    [113,168,288,305,319,323,327,331,333,335,336] [6,8,9,10,11,12] [9,10,11,12,13,14,15,16,17,18,19,20,21]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeOrbitBand

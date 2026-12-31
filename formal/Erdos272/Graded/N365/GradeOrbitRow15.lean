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

theorem small15 : Early 365 382 15 6 13 :=
  GradeOrbit.stop (E:=9) (s:=22) (k:=12) (h:=399) (ρ:=27)
    [mark 226 1 106,mark 22 2 36,mark 15 3 21,pin 225 5 63]
    [mark 226 1 93,mark 17 2 14]
    [100,151,179,282,304,318,322,326,330,332,334,335] [7,9,11,13] [10,11,12,13,14,15,16,17,18,22]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at15 : Adjacent 365 382 14 14 :=
  GradeOrbit.adjacent (E:=9) (s:=14) (k:=14) (h:=378) (ρ:=27)
    [mark 226 1 77,mark 21 2 28,mark 15 3 20,pin 225 5 57]
    [mark 226 1 112,mark 17 2 19]
    [70,222,271,281,289,303,307,311,315,317,319,320] [9,11,13] [10,11,12,13,14,15,16,17,18,21]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeOrbitBand

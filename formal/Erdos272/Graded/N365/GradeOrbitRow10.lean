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

theorem front9 : Early 365 382 9 6 9 ∧ Middle 365 382 9 :=
  GradeOrbit.step (E:=8) (s:=24) (k:=9) (h:=1402) (ρ:=16)
    [mark 226 1 669,mark 24 2 144,pin 225 5 533]
    [mark 226 1 32,mark 7 2 13]
    [698,859,863,865,867,868] [5,6,7] [6,7,8,9,24]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at10 : Adjacent 365 382 9 6 :=
  GradeOrbit.adjacent (E:=8) (s:=23) (k:=9) (h:=981) (ρ:=16)
    [mark 226 1 400,mark 19 2 102,mark 25 2 48,pin 225 5 316]
    [mark 226 1 91]
    [400,651,655,659,661,663,664] [5,6,7,8] [6,7,8,9,19,20,25]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeOrbitBand

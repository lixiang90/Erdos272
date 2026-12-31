module

public import Erdos272.Graded.N400.GradeSeries

@[expose] public section
namespace JSP233.GradeBandBelow
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem front9 : Early 383 393 9 6 9 ∧ Middle 383 393 9 :=
  step (s:=55) (k:=9) (h:=1522) (ρ:=0)
    [mark 226 1 760,mark 7 2 6,mark 16 2 66,mark 25 2 96,pin 225 5 582]
    []
    [758,930,934,936,938,939] [7] [6,7,16,25]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at10 : Adjacent 383 393 9 6 :=
  adjacent (s:=26) (k:=9) (h:=1518) (ρ:=0)
    [mark 226 1 126,mark 8 2 6,mark 17 2 77,mark 26 2 101,mark 35 2 63,
     pin 225 5 495]
    [mark 226 1 634]
    [506,1009,1013,1017,1019,1021,1022] [5,6,7,8] [6,7,8,17,26,35]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at11 : Adjacent 383 393 10 6 :=
  adjacent (s:=32) (k:=9) (h:=546) (ρ:=0)
    [mark 226 1 216,mark 9 2 9,mark 10 2 3,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 16,
     mark 18 2 8,pin 225 5 165]
    [mark 226 1 59]
    [215,304,367,371,375,377,379,380] [7,8,9] [7,8,9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem small12 : Early 383 393 12 6 10 :=
  GradeOmit.stop true (s:=23) (k:=11) (h:=537) (ρ:=0)
    [mark 226 1 114,pin 225 5 155]
    [mark 226 1 156,mark 10 2 3,mark 11 2 11,mark 12 2 5,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 16,mark 18 2 8,
     mark 19 2 6]
    [114,279,364,368,372,376,378,380,381] [6,8,9,10] [8,9,10,11,12,13,14,15,16,17,18,19]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem large12 : Early 383 393 12 11 12 :=
  GradeOmit.stop true (s:=23) (k:=11) (h:=513) (ρ:=0)
    [mark 226 1 157,mark 13 2 6,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 16,mark 18 2 8,mark 19 2 11,mark 20 2 3,mark 11 3 12,
     pin 225 5 135]
    [mark 226 1 101,mark 10 2 2,mark 12 2 5,mark 13 2 1]
    [157,336,360,364,368,372,374,376,377] [6,8,9,10] [8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at12 : Adjacent 383 393 11 12 :=
  adjacent (s:=25) (k:=11) (h:=531) (ρ:=0)
    [mark 226 1 179,mark 10 2 1,mark 13 2 7,mark 14 2 7,mark 15 2 11,
     mark 16 2 7,mark 17 2 16,mark 18 2 8,mark 19 2 11,mark 20 2 9,
     mark 21 2 3,mark 12 3 18,pin 225 5 135]
    [mark 226 1 88]
    [179,356,378,382,386,390,392,394,395] [6,8,9,10] [8,9,10,12,13,14,15,16,17,18,19,20,21]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeBandBelow

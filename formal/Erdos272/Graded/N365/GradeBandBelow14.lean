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

theorem small13 : Early 383 393 13 6 11 :=
  GradeOmit.stop true (s:=22) (k:=10) (h:=549) (ρ:=0)
    [mark 226 1 166,mark 11 2 2,mark 15 2 11,mark 16 2 7,mark 17 2 16,
     mark 18 2 8,mark 19 2 11,mark 20 2 9,mark 21 2 4,mark 22 2 9,
     mark 23 2 11,mark 14 3 28,pin 225 5 123]
    [mark 226 1 110]
    [182,257,294,408,412,416,420,422,424,425] [7,8,9,11] [8,9,10,11,14,15,16,17,18,19,20,21,22,23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem large13 : Early 383 393 13 12 13 :=
  GradeOmit.stop true (s:=21) (k:=12) (h:=564) (ρ:=0)
    [mark 226 1 142,mark 17 2 4,mark 18 2 8,mark 19 2 11,mark 20 2 9,
     mark 21 2 4,mark 22 2 9,mark 23 2 23,mark 13 3 24,mark 15 3 14,
     pin 225 5 118]
    [mark 226 1 142,mark 14 2 4,mark 16 2 7,mark 17 2 12]
    [141,354,424,428,432,436,440,442,444,445] [8,9,10,11] [8,9,10,11,13,14,15,16,17,18,19,20,21,22,23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at13 : Adjacent 383 393 12 13 :=
  adjacent (s:=32) (k:=12) (h:=543) (ρ:=0)
    [mark 226 1 150,mark 17 2 13,mark 18 2 8,mark 19 2 11,mark 20 2 9,
     mark 21 2 4,mark 22 2 9,mark 23 2 18,mark 12 3 16,mark 15 3 20,
     pin 225 5 113]
    [mark 226 1 123,mark 13 2 5,mark 16 2 7,mark 17 2 3]
    [150,348,408,412,416,420,424,426,428,429] [8,9,10,11] [8,9,10,11,12,13,15,16,17,18,19,20,21,22,23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem small14 : Early 383 393 14 6 12 :=
  GradeOmit.stop true (s:=32) (k:=11) (h:=468) (ρ:=0)
    [mark 226 1 144,mark 16 2 7,mark 17 2 16,mark 18 2 8,mark 19 2 11,
     mark 20 2 9,mark 21 2 4,mark 22 2 9,mark 23 2 4,mark 13 3 10,
     mark 14 3 7,mark 15 3 13,pin 225 5 89]
    [mark 226 1 90]
    [159,225,258,357,361,365,369,373,375,377,378] [6,8,9,10,11,12] [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at14 : Adjacent 383 393 13 13 :=
  adjacent (s:=19) (k:=13) (h:=486) (ρ:=0)
    [mark 226 1 115,mark 18 2 3,mark 19 2 11,mark 20 2 9,mark 21 2 4,
     mark 22 2 9,mark 23 2 11,mark 13 3 10,mark 15 3 20,mark 16 3 4,
     pin 225 5 91]
    [mark 226 1 128,mark 16 2 3,mark 17 2 16,mark 18 2 5]
    [117,303,364,373,377,381,385,389,391,393,394] [8,10,11,12] [9,10,11,12,13,15,16,17,18,19,20,21,22,23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeBandBelow

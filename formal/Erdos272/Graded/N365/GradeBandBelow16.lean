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

theorem small15 : Early 383 393 15 6 13 :=
  GradeOmit.stop true (s:=21) (k:=12) (h:=480) (ρ:=0)
    [mark 226 1 118,mark 19 2 2,mark 20 2 9,mark 21 2 4,mark 22 2 9,
     mark 23 2 16,mark 16 3 28,pin 225 5 83]
    [mark 226 1 122,mark 13 2 4,mark 17 2 16,mark 18 2 8,mark 19 2 9]
    [120,169,204,329,375,379,383,387,391,393,395,396] [7,9,10,11,13] [10,11,12,13,16,17,18,19,20,21,22,23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at15 : Adjacent 383 393 14 14 :=
  adjacent (s:=16) (k:=14) (h:=474) (ρ:=0)
    [mark 226 1 98,mark 18 2 23,mark 23 2 24,mark 17 3 23,pin 225 5 81]
    [mark 226 1 134,mark 23 2 29,mark 17 3 5]
    [105,291,354,362,371,375,379,383,387,389,391,392] [9,11,12,13] [10,11,12,13,17,18,23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem small16 : Early 365 393 16 6 12 :=
  GradeOmit.stop true (s:=17) (k:=11) (h:=420) (ρ:=0)
    [mark 226 1 129,mark 14 2 1,mark 17 2 16,mark 18 2 6,mark 19 2 11,
     mark 20 2 9,mark 21 2 4,mark 22 2 9,mark 23 2 9,mark 16 3 24,
     mark 18 4 2,pin 225 5 60]
    [mark 226 1 81]
    [144,203,232,245,254,338,342,346,350,354,356,358,359] [3,6,8,9,10,11,12,13,14] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at16 : Adjacent 365 393 15 13 :=
  adjacent (s:=15) (k:=13) (h:=420) (ρ:=0)
    [mark 226 1 105,mark 19 2 5,mark 20 2 9,mark 21 2 4,mark 22 2 9,
     mark 23 2 15,mark 17 3 31,mark 18 4 2,pin 225 5 54]
    [mark 226 1 107,mark 14 2 7,mark 15 2 3,mark 18 2 6,mark 19 2 6]
    [105,170,197,310,335,344,348,352,356,360,362,364,365] [3,6,8,9,10,11,12,13,14] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeBandBelow

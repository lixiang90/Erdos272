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

theorem at17 : Adjacent 365 393 16 6 :=
  adjacent (s:=16) (k:=14) (h:=390) (ρ:=0)
    [mark 226 1 148,mark 15 2 7,mark 18 2 8,mark 19 2 9,mark 20 2 9,
     mark 21 2 4,mark 22 2 9,mark 23 2 12,mark 17 3 25,mark 19 4 2,
     pin 225 5 42]
    [mark 226 1 47,mark 15 2 2]
    [150,215,247,301,314,317,326,330,334,338,342,344,346,347] [3,6,9,11,12,13,14,15] [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at18 : Adjacent 365 393 17 6 :=
  adjacent (s:=28) (k:=15) (h:=375) (ρ:=0)
    [mark 226 1 176,mark 16 2 4,mark 19 2 11,mark 20 2 9,mark 21 2 4,
     mark 22 2 9,mark 23 2 16,mark 18 3 26,pin 225 5 31]
    [mark 226 1 11,mark 16 2 1]
    [175,242,275,293,299,310,313,322,326,330,334,338,340,342,343] [3,6,9,11,12,14,16] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeBandBelow

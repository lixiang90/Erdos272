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

theorem at19 : Adjacent 365 393 18 6 :=
  adjacent (s:=20) (k:=16) (h:=408) (ρ:=0)
    [mark 226 1 196,mark 17 2 8,mark 23 2 47,mark 29 2 6,mark 22 3 27,
     pin 225 5 32]
    []
    [204,271,312,319,326,331,342,345,354,358,362,366,370,372,374,375] [3,6,10,14,17] [11,13,14,15,16,17,22,23,29]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at20 : Adjacent 365 393 19 6 :=
  adjacent (s:=26) (k:=17) (h:=390) (ρ:=0)
    [mark 226 1 187,mark 24 2 45,mark 30 2 4,mark 23 3 25,pin 225 5 21]
    []
    [195,260,291,305,312,319,324,335,338,347,351,355,359,363,365,367,368] [7,18] [12,14,15,16,17,18,23,24,30]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem last20 : Later 365 393 20 :=
  GradeTier.lift (s:=28) (k:=21) (h:=496) (ρ:=0)
    [mark 226 1 238,mark 22 2 9,mark 25 2 31,mark 28 2 35,mark 21 3 15,
     mark 24 3 11,mark 20 4 9,mark 23 4 8,pin 225 5 23]
    []
    [247,330,372,395,409,416,423,428,439,442,451,455,459,463,467,469,471,472] [12,13,14,15,16,17,18,19,20,21,22,23,25,28]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeBandBelow

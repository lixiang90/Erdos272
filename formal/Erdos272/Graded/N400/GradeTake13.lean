module

public import Erdos272.Graded.N400.GradeSeries

@[expose] public section
namespace JSP233.GradeTake
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem small13 : Early 394 499 13 6 11 :=
  GradeOmit.stop true (s:=20) (k:=10) (h:=585) (ρ:=0)
    [mark 226 1 180,mark 11 2 9,mark 17 2 22,mark 23 2 63,mark 16 3 33,pin 225 5 130]
    [mark 226 1 112]
    [194,279,321,437,441,445,449,451,453,454] [7,8,9,11] [8,9,10,11,16,17,23]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at13 : Adjacent 394 499 12 12 :=
  adjacent (s:=19) (k:=12) (h:=603) (ρ:=0)
    [mark 226 1 162,mark 14 2 5,mark 20 2 28,mark 23 2 38,mark 26 2 8,mark 13 3 21,
   mark 16 3 20,pin 225 5 128]
    [mark 226 1 139,mark 14 2 2,mark 17 2 16]
    [164,385,453,457,461,465,469,471,473,474] [8,9,10,11] [8,9,10,11,13,14,16,17,20,23,26]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

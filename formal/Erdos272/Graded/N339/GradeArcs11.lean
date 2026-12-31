module

public import Erdos272.Graded.N365.GradeOrbitCert

@[expose] public section
namespace JSP233.GradeArcs
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem at11 : Adjacent 354 364 10 6 :=
  GradeOrbit.adjacent (E:=8) (s:=28) (k:=9) (h:=484) (ρ:=24)
    [mark 226 1 181,mark 9 2 9,mark 10 2 7,mark 11 2 11,mark 12 2 6,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 8,
     pin 225 5 138]
    [mark 226 1 61]
    [180,261,332,336,340,342,344,345] [5,7,9] [7,8,9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeArcs

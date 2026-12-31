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

theorem small13 : Early 354 364 13 6 11 :=
  GradeOrbit.stop (E:=9) (s:=44) (k:=11) (h:=432) (ρ:=26)
    [mark 226 1 129,mark 12 2 3,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 16,mark 18 2 8,mark 19 2 5,mark 11 3 7,mark 13 3 7,
     pin 225 5 90]
    [mark 226 1 85,mark 11 2 4,mark 12 2 4]
    [128,195,302,324,328,332,336,338,340,341] [7,9,11] [8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at13 : Adjacent 354 364 12 12 :=
  GradeOrbit.adjacent (E:=10) (s:=32) (k:=12) (h:=444) (ρ:=30)
    [mark 226 1 115,mark 15 2 8,mark 16 2 7,mark 17 2 16,mark 18 2 8,
     mark 19 2 5,mark 21 2 4,mark 22 2 2,mark 12 3 14,mark 12 3 2,
     mark 12 3 4,pin 225 5 88]
    [mark 226 1 107,mark 13 2 7,mark 14 2 7,mark 15 2 3]
    [113,279,334,338,342,346,350,352,354,355] [8,10,11] [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeArcs

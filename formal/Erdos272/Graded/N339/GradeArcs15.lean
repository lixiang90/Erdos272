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

theorem at14 : Adjacent 354 364 13 6 :=
  GradeOrbit.adjacent (E:=10) (s:=22) (k:=12) (h:=383) (ρ:=36)
    [mark 226 1 116,mark 14 2 5,mark 15 2 11,mark 16 2 7,mark 17 2 16,
     mark 18 2 8,mark 12 3 6,mark 13 3 4,mark 13 3 4,pin 225 5 66]
    [mark 226 1 73,mark 12 2 2,mark 13 2 2,mark 14 2 2]
    [117,174,271,295,299,303,307,311,313,315,316] [6,8,9,10,11,12] [9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at15 : Adjacent 354 364 14 6 :=
  GradeOrbit.adjacent (E:=11) (s:=30) (k:=14) (h:=340) (ρ:=32)
    [mark 226 1 95,pin 225 5 54]
    [mark 226 1 66,mark 13 2 8,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 16]
    [99,177,236,255,264,268,272,276,280,282,284,285] [8,11,12,13] [10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeArcs

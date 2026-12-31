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

theorem front9 : Early 354 364 9 6 9 ∧ Middle 354 364 9 :=
  GradeOrbit.step (E:=9) (s:=28) (k:=9) (h:=1124) (ρ:=24)
    [mark 226 1 540,mark 9 2 9,mark 10 2 7,mark 11 2 11,mark 12 2 6,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 16,
     mark 18 2 8,mark 19 2 8,mark 21 2 1,pin 225 5 433]
    [mark 226 1 22,mark 7 2 6,mark 8 2 14]
    [559,681,685,687,689,690] [6,7] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at10 : Adjacent 354 364 9 6 :=
  GradeOrbit.adjacent (E:=8) (s:=32) (k:=9) (h:=969) (ρ:=16)
    [mark 226 1 390,mark 8 2 6,mark 9 2 10,mark 10 2 3,mark 11 2 11,
     mark 12 2 5,mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 16,mark 18 2 8,mark 19 2 11,mark 20 2 1,mark 21 2 4,
     mark 22 2 9,mark 23 2 25,mark 24 2 4,mark 25 2 3,pin 225 5 312]
    [mark 226 1 95]
    [390,643,647,651,653,655,656] [6,7,8] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeArcs

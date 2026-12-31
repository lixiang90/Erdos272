module

public import Erdos272.Graded.N365.GradeOrbitCert

@[expose] public section
namespace JSP233.GradeOrbitBand
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem at11 : Adjacent 365 382 10 6 :=
  GradeOrbit.adjacent (E:=9) (s:=28) (k:=10) (h:=480) (ρ:=27)
    [mark 226 1 190,mark 11 2 20,mark 14 2 21,mark 16 2 18,pin 225 5 143]
    [mark 226 1 50,mark 9 2 7]
    [189,312,323,327,331,333,335,336] [7,9] [7,8,9,10,11,12,13,14,15,16,17]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem at12 : Adjacent 365 382 11 6 :=
  GradeOrbit.adjacent (E:=9) (s:=24) (k:=11) (h:=423) (ρ:=27)
    [mark 226 1 141,mark 11 2 10,mark 14 2 21,mark 15 2 11,mark 17 2 12,
     pin 225 5 109]
    [mark 226 1 69,mark 11 2 8]
    [143,274,296,300,304,308,310,312,313] [6,8,9,10] [8,9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeOrbitBand

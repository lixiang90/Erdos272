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

theorem at19 : Adjacent 394 499 18 6 :=
  adjacent (s:=21) (k:=16) (h:=408) (ρ:=0)
    [mark 226 1 196,mark 17 2 8,mark 23 2 47,mark 29 2 6,mark 22 3 27,pin 225 5 32]
    []
    [204,271,312,319,326,331,342,345,354,358,362,366,370,372,374,375] [12,17] [11,13,14,15,16,17,22,23,29]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 53 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTake

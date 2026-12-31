module

public import Erdos272.Graded.N339.GradeGapsCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeBridgeRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem at15 : Adjacent 290 309 14 6 :=
  GradeGaps.adjacent (E:=12) (s:=26) (k:=14) (h:=274) (ρ:=⟨38,3,5⟩)
    [mark 226 1 126,mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 3,pin 225 5 31]
    []
    [131,178,209,212,221,225,229,233,237,239,241,242] [7,10,12,13] [9,10,11,12,13,14,15,16,17,18,19]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 19 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeBridgeRun

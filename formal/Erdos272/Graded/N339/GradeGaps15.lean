module

public import Erdos272.Graded.N339.GradeGapsCert

@[expose] public section
namespace JSP233.GradeGapsBand
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem at15 : Adjacent 339 353 14 6 :=
  GradeGaps.adjacent (E:=11) (s:=28) (k:=14) (h:=320) (ρ:=⟨32,1,5⟩)
    [mark 226 1 78,mark 17 2 5,pin 225 5 47]
    [mark 226 1 68,mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 8]
    [83,168,219,242,251,255,259,263,267,269,271,272] [7,10,12,13] [10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 7 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeGapsBand

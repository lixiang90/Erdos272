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

theorem at14 : Adjacent 339 353 13 6 :=
  GradeGaps.adjacent (E:=10) (s:=28) (k:=12) (h:=363) (ρ:=⟨33,0,5⟩)
    [mark 226 1 106,mark 14 2 4,mark 15 2 11,mark 16 2 7,mark 17 2 16,
     mark 18 2 4,mark 12 3 7,mark 13 3 5,pin 225 5 61]
    [mark 226 1 68,mark 12 2 1,mark 13 2 2,mark 14 2 3]
    [109,162,252,280,284,288,292,296,298,300,301] [7,9,10,11,12] [9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 7 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeGapsBand

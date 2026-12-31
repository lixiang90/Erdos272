module

public import Erdos272.Graded.N339.GradeGapsCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeDeltaRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem at15 : Adjacent 310 338 14 6 :=
  GradeGaps.adjacent (E:=11) (s:=28) (k:=13) (h:=311) (ρ:=⟨39,0,5⟩)
    [mark 226 1 108,mark 13 2 4,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 9,pin 225 5 43]
    [mark 226 1 37,mark 13 2 5]
    [111,161,209,237,246,250,254,258,262,264,266,267] [7,10,12,13] [10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 28 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeDeltaRun

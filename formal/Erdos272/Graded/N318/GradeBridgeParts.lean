module

public import Erdos272.Graded.N339.GradeCentreCert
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

theorem small14Left : Early 310 317 14 6 10 :=
  GradeGaps.stop (E:=10) (s:=31) (k:=10) (h:=318) (ρ:=⟨35,3,5⟩)
    [mark 226 1 120,mark 12 2 7,mark 13 2 7,mark 14 2 7,mark 15 2 11,
     mark 16 2 7,pin 225 5 58]
    [mark 226 1 32]
    [124,174,184,206,242,246,250,254,256,258,259] [3,7,12] [9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 7 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem small14Right : Early 310 317 14 11 12 :=
  GradeCentre.stop (E:=10) (s:=25) (k:=11) (h:=338) (ρ:=⟨35,3,5⟩)
    [mark 226 1 85,mark 12 2 3,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 14,mark 13 3 10,pin 225 5 54]
    [mark 226 1 74,mark 12 2 1]
    [107,145,182,261,266,270,274,278,280,282,283] [7,9,10,12] [9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 7 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeBridgeRun

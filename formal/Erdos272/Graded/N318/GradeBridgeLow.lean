module

public import Erdos272.Graded.N339.GradeCentreCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeBridgeRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem at14Low : Adjacent 290 317 13 13 :=
  GradeCentre.adjacent (E:=11) (s:=22) (k:=13) (h:=306) (ρ:=⟨36,3,5⟩)
    [mark 226 1 68,mark 14 2 1,mark 15 2 11,mark 16 2 7,mark 17 2 5,
     mark 12 3 7,pin 225 5 46]
    [mark 226 1 78,mark 12 2 1,mark 13 2 7,mark 14 2 6]
    [72,185,229,238,242,246,250,254,256,258,259] [8,10,11,12] [9,10,11,12,13,14,15,16,17,18,19]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 27 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeBridgeRun

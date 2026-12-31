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

theorem at14 : Adjacent 318 338 13 13 :=
  GradeCentre.adjacent (E:=11) (s:=30) (k:=13) (h:=332) (ρ:=⟨42,3,5⟩)
    [mark 226 1 84,mark 13 2 2,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 5,mark 12 3 5,pin 225 5 56]
    [mark 226 1 76,mark 12 2 4,mark 13 2 7]
    [87,206,245,254,258,262,266,270,272,274,275] [9,11,12] [9,10,11,12,13,14,15,16,17,18,19]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 20 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeBridgeRun

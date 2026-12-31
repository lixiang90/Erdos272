module

public import Erdos272.Graded.N339.GradeCentreCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeCentreRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem at13 : Adjacent 339 347 12 12 :=
  GradeCentre.adjacent (E:=10) (s:=25) (k:=12) (h:=411) (ρ:=⟨35,3,5⟩)
    [mark 226 1 105,mark 14 2 3,mark 15 2 11,mark 16 2 7,mark 17 2 16,
     mark 18 2 8,mark 11 3 11,mark 12 3 2,mark 12 3 4,pin 225 5 80]
    [mark 226 1 98,mark 12 2 2,mark 13 2 7,mark 14 2 4]
    [104,257,309,313,317,321,325,327,329,330] [8,10,11] [8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeCentreRun

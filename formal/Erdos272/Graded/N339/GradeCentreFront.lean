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

theorem early12 : Early 339 347 12 11 12 :=
  GradeCentre.stop (E:=9) (s:=28) (k:=11) (h:=401) (ρ:=⟨30,3,5⟩)
    [mark 226 1 109,mark 11 2 7,mark 12 2 5,mark 13 2 7,mark 14 2 7,
     mark 15 2 11,mark 16 2 7,mark 17 2 2,pin 225 5 100]
    [mark 226 1 89,mark 10 2 7,mark 11 2 4]
    [111,255,283,287,291,295,297,299,300] [8,9,10] [8,9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeCentreRun

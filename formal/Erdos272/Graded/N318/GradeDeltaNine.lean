module

public import Erdos272.Graded.N339.GradeCentreCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeDeltaRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem front9 : Early 318 338 9 6 9 ∧ Middle 318 338 9 :=
  GradeCentre.step (E:=7) (s:=34) (k:=9) (h:=933) (ρ:=⟨18,0,5⟩)
    [mark 226 1 465,mark 8 2 6,mark 9 2 10,mark 10 2 3,mark 11 2 11,
     mark 12 2 5,mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 16,mark 18 2 3,pin 225 5 355]
    [mark 7 2 6]
    [466,568,572,574,576,577] [6,7] [6,7,8,9,10,11,12,13,14,15,16,17,18,19]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 20 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeDeltaRun

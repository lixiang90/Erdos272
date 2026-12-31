module

public import Erdos272.Graded.N318.GradeTrioLate
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeTrioRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem late12 : GradeTrio.Later 318 338 11 :=
  GradeTrio.lift (E:=9) (s:=30) (h:=377) (ρ:=⟨29,3,5⟩) (k:=11)
    [mark 226 1 128,mark 10 2 6,mark 11 2 12,mark 12 2 5,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 5,pin 225 5 92]
    [mark 226 1 58]
    [130,250,267,271,275,279,281,283,284] [8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 20 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTrioRun

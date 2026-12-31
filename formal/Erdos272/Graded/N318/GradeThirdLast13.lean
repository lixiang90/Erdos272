module

public import Erdos272.Graded.N318.GradeThirdLate
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeTernRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem late13 : GradeTern.Later 318 338 12 :=
  GradeTern.lift (u3:=22) (E:=10) (s:=34) (h:=348) (ρ:=⟨39,6,5⟩) (k:=12)
    [mark 226 1 106,mark 11 2 7,mark 12 2 8,mark 13 2 7,mark 14 2 7,
     mark 15 2 11,mark 16 2 5,pin 225 5 51]
    [mark 226 1 66,mark 11 2 4]
    [106,227,253,257,261,265,269,271,273,274] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 20 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTernRun

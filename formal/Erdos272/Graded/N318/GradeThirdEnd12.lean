module

public import Erdos272.Graded.N318.GradeTwinLimit
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeTernRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem end12 : GradeTwin.Terminal 318 338 12 :=
  GradeTern.certify (u3:=58) (a:=318) (high:=338) (o:=12) (m:=11) (t:=11) (l:=12)
    (L:=GradeTwin.prices 12) (E:=9) (s:=23) (h:=377) (ρ:=⟨29,3,5⟩)
    [mark 226 1 133,mark 10 2 6,mark 11 2 12,mark 12 2 5,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 5,pin 225 5 34]
    [mark 226 1 53]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 11 [135,250,267,271,275,279,281,283,284]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 10 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTernRun

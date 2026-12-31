module

public import Erdos272.Graded.N318.GradeTwinProbe
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeTwinRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem end13 : GradeTwin.Terminal 318 338 13 :=
  GradeTwin.certify (levels:=[60,75,82,85,87,89,91,94]) (u3:=37) (a:=318) (high:=338) (o:=13) (m:=12) (t:=12) (l:=13)
    (L:=GradeTwin.prices 13) (E:=9) (s:=23) (h:=351) (ρ:=⟨34,3,5⟩)
    [mark 226 1 110,mark 11 2 7,mark 12 2 7,mark 13 2 7,mark 14 2 7,
     mark 15 2 11,mark 16 2 7,mark 17 2 1,pin 225 5 37]
    [mark 226 1 63,mark 11 2 4]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 12 [109,229,242,259,263,267,271,273,275,276]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 20 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTwinRun

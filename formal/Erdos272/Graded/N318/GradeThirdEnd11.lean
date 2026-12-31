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

theorem end11 : GradeTern.Terminal 318 338 11 :=
  GradeTern.certify (u3:=70) (a:=318) (high:=338) (o:=11) (m:=10) (t:=10) (l:=11)
    (L:=GradeTern.prices 11) (E:=8) (s:=26) (h:=440) (ρ:=⟨24,3,5⟩)
    [mark 226 1 146,mark 9 2 9,mark 10 2 4,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 2,
     pin 225 5 52]
    [mark 226 1 73]
    [7,8,9,10,11,12,13,14,15,16,17,18,19,20] 10 [146,291,304,308,312,314,316,317]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 10 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeTernRun

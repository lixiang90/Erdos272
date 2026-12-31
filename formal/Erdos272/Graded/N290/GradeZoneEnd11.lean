module

public import Erdos272.Graded.N290.GradeZoneCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeZoneRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem end11 : GradeQuad.Terminal 290 293 11 :=
  GradePeak.Panel.Reuse.certify (levels:=[60,78,84,87,89,91,93,95]) (u3:=101) (u4:=22) (a:=290) (high:=293) (o:=11) (m:=10) (t:=10) (l:=11)
    (L:=GradeQuad.prices 11) (E:=8) (s:=28) (h:=441) (ρ:=⟨21,3,5⟩)
    [mark 226 1 142,mark 9 2 9,mark 10 2 3,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 3]
    [mark 226 1 77]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 10 [142,291,304,308,312,314,316,317]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 3 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeZoneRun

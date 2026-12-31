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

theorem end12 : GradeQuad.Terminal 290 293 12 :=
  GradePeak.Panel.Reuse.certify (levels:=[60,72,78,81,83,85,86,87,88,89,90,91,93,95]) (u3:=56) (u4:=33) (a:=290) (high:=293) (o:=12) (m:=11) (t:=11) (l:=12)
    (L:=GradeQuad.prices 12) (E:=9) (s:=26) (h:=368) (ρ:=⟨29,4,6⟩)
    [mark 226 1 118,mark 10 2 6,mark 11 2 11,mark 12 2 5,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 4]
    [mark 226 1 63]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 11 [121,244,261,265,269,273,275,277,278]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 3 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeZoneRun

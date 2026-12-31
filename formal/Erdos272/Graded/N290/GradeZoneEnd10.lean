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

theorem end10 : GradeQuad.Terminal 290 293 10 :=
  GradePeak.Panel.Reuse.certify (levels:=[60,85,90,93,96]) (u3:=240) (u4:=81) (a:=290) (high:=293) (o:=10) (m:=9) (t:=9) (l:=10)
    (L:=GradeQuad.prices 10) (E:=7) (s:=35) (h:=1014) (ρ:=⟨18,0,5⟩)
    [mark 226 1 406,mark 8 2 6,mark 9 2 9,mark 10 2 3,mark 11 2 12,
     mark 12 2 5,mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 16,mark 18 2 8,mark 19 2 11,mark 21 2 4,mark 22 2 9,
     mark 23 2 25,mark 24 2 4,mark 25 2 16]
    [mark 226 1 101]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] 9 [405,673,683,687,689,691,692]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 3 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeZoneRun

module

public import Erdos272.Graded.N310.GradeQuadLimit
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeQuadRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem end9 : GradeQuad.Terminal 290 317 9 :=
  GradeQuad.certify (levels:=[65,79,87,92,95,97,98]) (u3:=259) (u4:=117) (a:=290) (high:=317) (o:=9) (m:=8) (t:=8) (l:=9)
    (L:=GradeQuad.prices 9) (E:=7) (s:=35) (h:=977) (ρ:=⟨18,0,5⟩)
    [mark 226 1 459,mark 7 2 1,mark 8 2 6,mark 9 2 10,mark 10 2 3,
     mark 11 2 11,mark 12 2 5,mark 13 2 7,mark 14 2 7,mark 15 2 11,
     mark 16 2 7,mark 17 2 16,mark 18 2 4]
    [mark 226 1 28,mark 7 2 5]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 9 [488,591,595,597,599,600]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 27 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeQuadRun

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

theorem late10 : GradeQuad.Later 290 317 9 :=
  GradeQuad.lift (levels:=[65,79,87,92,95,97,98]) (u3:=210) (u4:=115) (E:=7) (s:=35) (h:=1026) (ρ:=⟨18,0,5⟩) (k:=9)
    [mark 226 1 489,mark 8 2 6,mark 9 2 9,mark 10 2 3,mark 11 2 12,
     mark 12 2 5,mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 16,mark 18 2 8,mark 19 2 11,mark 21 2 4,mark 22 2 9,
     mark 23 2 25,mark 24 2 4,mark 25 2 18]
    [mark 226 1 24]
    [488,681,691,695,697,699,700] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 27 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeQuadRun

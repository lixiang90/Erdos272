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

def cost8 (n : ℕ) : List GradeTern.Caps :=
  [⟨GradeFour.ceiling n 8,GradeTern.ceiling n 8,8,0⟩]

theorem end8 : GradeQuad.Band 290 317 7 7 8 cost8 :=
  GradeQuad.certify (levels:=[70,88,94,97,98]) (u3:=189) (u4:=68) (a:=290) (high:=317) (o:=8) (m:=7) (t:=7) (l:=8)
    (L:=cost8) (E:=6) (s:=35) (h:=540) (ρ:=⟨10,0,4⟩)
    [mark 226 1 243]
    [mark 226 1 20]
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] 8 [269,277,279,281,282]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 27 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeQuadRun

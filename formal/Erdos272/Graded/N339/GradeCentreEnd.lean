module

public import Erdos272.Graded.N339.GradeCentreCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeCentreRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem end12 : GradeArcs.Terminal 339 347 12 :=
  GradeCentre.certify (a:=339) (high:=347) (o:=12) (m:=11) (t:=11) (l:=12)
    (L:=GradeArcs.prices 12) (E:=9) (s:=28) (h:=401) (ρ:=⟨33,3,5⟩)
    [mark 226 1 120,mark 10 2 1,mark 11 2 11,mark 12 2 7,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 7,pin 225 5 100]
    [mark 226 1 78,mark 10 2 6]
    [8,9,10,11,12,13,14,15,16,17,18] 11 [122,260,283,287,291,295,297,299,300]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 8 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeCentreRun

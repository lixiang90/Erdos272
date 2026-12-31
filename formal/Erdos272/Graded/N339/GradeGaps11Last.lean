module

public import Erdos272.Graded.N339.GradeGapsCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeGapsBand
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem end11 : GradeArcs.Terminal 339 353 11 :=
  GradeGaps.certify (a:=339) (high:=353) (o:=11) (m:=10) (t:=10) (l:=11)
    (L:=GradeArcs.prices 11) (E:=8) (s:=27) (h:=453) (ρ:=⟨21,0,5⟩)
    [mark 226 1 156,mark 9 2 9,mark 10 2 4,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 5,
     pin 225 5 127]
    [mark 226 1 68]
    [7,8,9,10,11,12,13,14,15,16,17,18] 10 [156,299,312,316,320,322,324,325]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem late11 : Later 339 353 10 :=
  GradeGaps.lift (E:=8) (s:=27) (h:=453) (ρ:=⟨21,0,5⟩) (k:=10)
    [mark 226 1 156,mark 9 2 9,mark 10 2 4,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 5,
     pin 225 5 127]
    [mark 226 1 68]
    [156,299,312,316,320,322,324,325] [7,8,9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeGapsBand

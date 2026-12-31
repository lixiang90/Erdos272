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

theorem small12 : Early 339 353 12 6 10 :=
  GradeGaps.stop (E:=9) (s:=35) (k:=10) (h:=406) (ρ:=⟨28,4,6⟩)
    [mark 226 1 129,mark 10 2 4,mark 11 2 12,mark 12 2 5,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 3,pin 225 5 102]
    [mark 226 1 71,mark 10 2 1]
    [132,197,285,290,294,298,300,302,303] [6,8,10] [8,9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem late12 : Later 339 353 11 :=
  GradeGaps.lift (E:=9) (s:=32) (h:=401) (ρ:=⟨33,3,5⟩) (k:=11)
    [mark 226 1 123,mark 10 2 3,mark 11 2 11,mark 12 2 7,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 7,pin 225 5 100]
    [mark 226 1 75,mark 10 2 4]
    [125,262,283,287,291,295,297,299,300] [8,9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 14 (apply chunk 1; · as_aux_lemma => decide +kernel)
        decide +kernel)

end JSP233.GradeGapsBand

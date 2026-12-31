module

public import Erdos272.Graded.N400.GradeRange

@[expose] public section
namespace JSP233.GradeRange
open RowWindow (Row)
open RowWindow.Row GapCorePoint
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

private def rows28_4 : List Row :=
  [mark 30 1 13,mark 31 1 18,mark 32 1 16,mark 33 1 22,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 10,mark 27 2 26,mark 28 2 8,mark 29 2 28,
   mark 30 2 3]

theorem fill28_486 : Full 486 698 28 37 :=
  full (h:=510) (ρ:=0) rows28_4 [19,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 53 (apply chunk 4; · as_aux_lemma => decide +kernel)
      decide +kernel)

end JSP233.GradeRange

module

public import Erdos272.Graded.N400.GradeRange

@[expose] public section
namespace JSP233.GradeRange
open RowWindow (Row)
open RowWindow.Row GapCorePoint
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

private def rows24_5 : List Row :=
  [mark 30 1 6,mark 31 1 18,mark 32 1 16,mark 33 1 22,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 6,mark 26 2 11,
   mark 27 2 26,mark 28 2 8,mark 29 2 28,mark 30 2 11,mark 23 3 6,
   mark 24 3 12,mark 25 3 16,mark 26 3 1,mark 23 4 13]

theorem fill24_472 : Full 472 698 24 27 :=
  full (h:=525) (ρ:=85) rows24_5 [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 75 (apply chunk 3; · as_aux_lemma => decide +kernel)
      decide +kernel)

end JSP233.GradeRange

module

public import Erdos272.Graded.N400.GradeRange

@[expose] public section
namespace JSP233.GradeRange
open RowWindow (Row)
open RowWindow.Row GapCorePoint
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

private def rows25_0 : List Row :=
  [mark 27 1 9,mark 28 1 8,mark 29 1 28,mark 30 1 16,mark 31 1 18,
   mark 32 1 16,mark 33 1 22,mark 34 1 12,mark 35 1 34,mark 36 1 2,
   mark 24 2 12,mark 25 2 16,mark 26 2 12,mark 27 2 17]

theorem fill25_400 : Full 400 471 25 27 :=
  full (h:=396) (ρ:=0) rows25_0 [17,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 18 (apply chunk 4; · as_aux_lemma => decide +kernel)
      decide +kernel)

private def rows23_0 : List Row :=
  [mark 25 1 4,mark 26 1 12,mark 27 1 26,mark 28 1 8,mark 29 1 28,
   mark 30 1 9,mark 22 2 8,mark 23 2 18,mark 24 2 12,mark 25 2 13]

theorem fill23_400 : Full 400 471 23 25 :=
  full (h:=357) (ρ:=72) rows23_0 [15,18,19,20,21,22,23,24,25,26,27,28,29,30]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 14 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

end JSP233.GradeRange

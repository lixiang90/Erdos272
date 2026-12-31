module

public import Erdos272.Graded.N400.GradeRange

@[expose] public section
namespace JSP233.GradeRange
open RowWindow (Row)
open RowWindow.Row GapCorePoint
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

private def rows32_0 : List Row :=
  [mark 31 1 18,mark 32 1 16,mark 33 1 17]

theorem fill32_400 : Full 400 403 32 33 :=
  full (h:=343) (ρ:=0) rows32_0 [25,30,31,32,33]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      decide +kernel)

theorem fill32_404 : Full 404 423 32 34 :=
  full (h:=343) (ρ:=0) rows32_0 [25,30,31,32,33]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 2 (apply chunk 10; · as_aux_lemma => decide +kernel)
      decide +kernel)

private def rows28_0 : List Row :=
  [mark 27 1 26,mark 28 1 8,mark 29 1 28,mark 30 1 16,mark 31 1 18,
   mark 32 1 16,mark 33 1 22,mark 34 1 12,mark 35 1 20]

theorem fill28_400 : Full 400 423 28 31 :=
  full (h:=380) (ρ:=0) rows28_0 [21,25,26,27,28,29,30,31,32,33,34,35]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 4 (apply chunk 6; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem fill28_424 : Full 424 485 28 34 :=
  full (h:=380) (ρ:=0) rows28_0 [21,25,26,27,28,29,30,31,32,33,34,35]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 10 (apply chunk 6; · as_aux_lemma => decide +kernel)
      decide +kernel)

end JSP233.GradeRange

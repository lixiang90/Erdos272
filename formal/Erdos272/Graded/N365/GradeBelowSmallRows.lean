module

public import Erdos272.Graded.N365.GradeBelowRoot

@[expose] public section
namespace JSP233.GradeBelow
open RowWindow.Row
open GradeRange (chunk)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000

theorem short25 : Short 25 :=
  short_table (l:=25) (u:=282)
    [mark 24 1 12,mark 25 1 16,mark 26 1 12,mark 27 1 26,mark 28 1 8,
     mark 29 1 28,mark 30 1 6]
    [18,22,23,24,25,26,27,28,29,30]
    (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem short26 : Short 26 :=
  short_table (l:=26) (u:=332)
    [mark 25 1 16,mark 26 1 12,mark 27 1 26,mark 28 1 8,mark 29 1 28,
     mark 30 1 16,mark 31 1 18,mark 32 1 16,mark 33 1 6]
    [19,23,24,25,26,27,28,29,30,31,32,33]
    (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem short27 : Short 27 :=
  short_table (l:=27) (u:=340)
    [mark 26 1 12,mark 27 1 26,mark 28 1 8,mark 29 1 28,mark 30 1 16,
     mark 31 1 18,mark 32 1 16,mark 33 1 14]
    [20,24,25,26,27,28,29,30,31,32,33]
    (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem short28 : Short 28 :=
  short_table (l:=28) (u:=380)
    [mark 27 1 26,mark 28 1 8,mark 29 1 28,mark 30 1 16,mark 31 1 18,
     mark 32 1 16,mark 33 1 22,mark 34 1 12,mark 35 1 20]
    [21,25,26,27,28,29,30,31,32,33,34,35]
    (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem short29 : Short 29 :=
  short_table (l:=29) (u:=402)
    [mark 28 1 8,mark 29 1 28,mark 30 1 16,mark 31 1 18,mark 32 1 16,
     mark 33 1 22,mark 34 1 12,mark 35 1 34,mark 36 1 8]
    [22,26,27,28,29,30,31,32,33,34,35,36]
    (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem short30 : Short 30 :=
  short_table (l:=30) (u:=440)
    [mark 29 1 28,mark 30 1 16,mark 31 1 18,mark 32 1 16,mark 33 1 22,
     mark 34 1 12,mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 6]
    [23,27,28,29,30,31,32,33,34,35,36,37,38]
    (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

end JSP233.GradeBelow

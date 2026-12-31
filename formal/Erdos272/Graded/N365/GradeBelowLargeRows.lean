module

public import Erdos272.Graded.N365.GradeBelowRoot

@[expose] public section
namespace JSP233.GradeBelow
open RowWindow.Row
open GradeRange (chunk)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000

theorem short31 : Short 31 :=
  short_table (l:=31) (u:=460)
    [mark 30 1 16,mark 31 1 18,mark 32 1 16,mark 33 1 22,mark 34 1 12,
     mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 10]
    [23,28,29,30,31,32,33,34,35,36,37,38,39]
    (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem short32 : Short 32 :=
  short_table (l:=32) (u:=526)
    [mark 31 1 18,mark 32 1 16,mark 33 1 22,mark 34 1 12,mark 35 1 34,
     mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,mark 40 1 12,
     mark 41 1 26]
    [24,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
    (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem short33 : Short 33 :=
  short_table (l:=33) (u:=526)
    [mark 32 1 16,mark 33 1 22,mark 34 1 12,mark 35 1 34,mark 36 1 18,
     mark 37 1 22,mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 26]
    [25,30,31,32,33,34,35,36,37,38,39,40,41]
    (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem short34 : Short 34 :=
  short_table (l:=34) (u:=586)
    [mark 33 1 22,mark 34 1 12,mark 35 1 34,mark 36 1 18,mark 37 1 22,
     mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
     mark 43 1 22,mark 44 1 4]
    [26,31,32,33,34,35,36,37,38,39,40,41,42,43,44]
    (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem short35 : Short 35 :=
  short_table (l:=35) (u:=618)
    [mark 34 1 12,mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
     mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
     mark 44 1 22,mark 45 1 14]
    [27,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

end JSP233.GradeBelow

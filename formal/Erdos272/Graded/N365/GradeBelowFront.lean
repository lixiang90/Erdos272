module

public import Erdos272.Graded.N365.GradeBelowMass

@[expose] public section
namespace JSP233.GradeBelow
open RowWindow.Row
open GradeRange (chunk)
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

theorem high21 : Reject 363 21 (fun _ => 21) :=
  reject (d:=6) (a:=363) (l:=21) (limit:=fun _ => 21) (h:=336) (ρ:=61)
    [mark 29 1 27,mark 28 1 8,mark 27 1 26,mark 26 1 12,mark 25 1 16,
     mark 24 1 6,mark 24 2 6,mark 23 2 21,mark 22 2 9,mark 21 2 12,
     mark 21 3 2,mark 20 3 9,mark 31 3 2]
    [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 7 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem high22 : Reject 326 22 (fun _ => 22) :=
  reject (d:=5) (a:=326) (l:=22) (limit:=fun _ => 22) (h:=321) (ρ:=33)
    [mark 30 1 13,mark 29 1 28,mark 28 1 8,mark 27 1 26,mark 26 1 12,
     mark 25 1 16,mark 24 1 12,mark 21 1 4,mark 23 2 20,mark 22 2 9,
     mark 21 2 13]
    [14,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 18 (apply chunk 4; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem high23 : Reject 308 23 (fun _ => 23) :=
  reject (d:=5) (a:=308) (l:=23) (limit:=fun _ => 23) (h:=278) (ρ:=33)
    [mark 22 2 7,mark 21 2 4,mark 28 1 5,mark 27 1 26,mark 26 1 12,
     mark 25 1 16,mark 24 1 12,mark 23 1 18,mark 22 1 1]
    [16,19,20,21,22,23,24,25,26,27,28,29,30,31]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 22 (apply chunk 4; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem high24 : Reject 314 24 (fun _ => 24) :=
  reject (d:=5) (a:=314) (l:=24) (limit:=fun _ => 24) (h:=286) (ρ:=0)
    [mark 30 1 10,mark 29 1 28,mark 28 1 8,mark 27 1 26,mark 26 1 12,
     mark 25 1 16,mark 24 1 12,mark 23 1 7,mark 23 2 11]
    [17,21,22,23,24,25,26,27,28,29,30]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 21 (apply chunk 4; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem high25 : Reject 304 25 (fun _ => 25) :=
  reject (d:=4) (a:=304) (l:=25) (limit:=fun _ => 25) (h:=273) (ρ:=0)
    [mark 29 1 25,mark 28 1 8,mark 27 1 26,mark 26 1 12,mark 25 1 16,
     mark 24 1 12]
    [19,22,23,24,25,26,27,28,29]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 15 (apply chunk 6; · as_aux_lemma => decide +kernel)
      decide +kernel)

end JSP233.GradeBelow

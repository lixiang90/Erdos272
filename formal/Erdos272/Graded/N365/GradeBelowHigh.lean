module

public import Erdos272.Graded.N365.GradeBelowMass

@[expose] public section
namespace JSP233.GradeBelow
open RowWindow.Row
open GradeRange (chunk)
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

theorem high26 : Reject 314 26 (fun _ => 26) :=
  reject (d:=5) (a:=314) (l:=26) (limit:=fun _ => 26) (h:=294) (ρ:=0)
    [mark 31 1 3,mark 30 1 16,mark 29 1 28,mark 28 1 8,mark 27 1 26,
     mark 26 1 12,mark 25 1 16]
    [19,23,24,25,26,27,28,29,30,31]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 14 (apply chunk 6; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem high27 : Reject 322 27 (fun n => if n<339 then 27 else 28) :=
  reject (d:=5) (a:=322) (l:=27) (limit:=fun n => if n<339 then 27 else 28) (h:=278) (ρ:=0)
    [mark 30 1 2,mark 29 1 28,mark 28 1 8,mark 27 1 26,mark 26 1 12]
    [20,24,25,26,27,28,29,30,31,32]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 12 (apply chunk 6; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem high29 : Reject 339 29 (fun _ => 29) :=
  reject (d:=5) (a:=339) (l:=29) (limit:=fun _ => 29) (h:=285) (ρ:=0)
    [mark 30 1 9,mark 29 1 28,mark 28 1 8]
    [23,27,28,29,30]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 10 (apply chunk 6; · as_aux_lemma => decide +kernel)
      decide +kernel)

theorem high30 : Reject 347 30 (fun _ => 30) :=
  reject (d:=4) (a:=347) (l:=30) (limit:=fun _ => 30) (h:=294) (ρ:=0)
    [mark 31 1 2,mark 30 1 16,mark 29 1 28]
    [24,28,29,30,31]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      iterate 8 (apply chunk 6; · as_aux_lemma => decide +kernel)
      decide +kernel)

end JSP233.GradeBelow

module

public import Erdos272.Graded.N290.GradeZoneCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeZoneRun
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

private theorem divide {α : Type} {xs : List α} {f : α → Bool} (k : ℕ)
    (front : (xs.take k).all f=true) (back : (xs.drop k).all f=true) :
    xs.all f=true := by
  simpa only [List.take_append_drop] using
    (show (xs.take k ++ xs.drop k).all f=true by rw [List.all_append,front,back];rfl)

private theorem point {n : ℕ} {f : ℕ → Bool} (p : f n=true) :
    (List.range' n 1).all f=true := by simpa using p

theorem early13 : Early 290 293 13 12 13 :=
  GradePeak.Panel.Reuse.stop (levels:=[60,72,81,85,88,92]) (u3:=28) (u4:=44) (E:=10) (s:=28) (k:=12) (h:=343) (ρ:=⟨31,3,5⟩)
    [mark 226 1 77,mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7]
    [mark 226 1 91,mark 11 2 11,mark 12 2 6]
    [78,210,249,253,257,261,265,267,269,270] [8,10,11] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      iterate 3
        apply chunk 1
        · apply point
          unfold GradePeak.Panel.Reuse.probe
          apply divide 2 <;> as_aux_lemma => decide +kernel
      apply point
      unfold GradePeak.Panel.Reuse.probe
      apply divide 2 <;> as_aux_lemma => decide +kernel)

end JSP233.GradeZoneRun

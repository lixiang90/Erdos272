module

public import Erdos272.Graded.N339.GradeCentreCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeTrioRun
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

theorem small11 : Early 318 338 11 6 9 :=
  GradeCentre.stop (E:=8) (s:=32) (k:=9) (h:=465) (ρ:=⟨21,0,5⟩)
    [mark 226 1 156,mark 9 2 9,mark 10 2 4,mark 11 2 12,mark 12 2 5,
     mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 7,
     pin 225 5 131]
    [mark 226 1 74]
    [156,233,320,324,328,330,332,333] [4,5,7,9] [7,8,9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      iterate 20
        apply chunk 1
        · apply point
          unfold GradeCentre.probe
          apply divide 4 <;> as_aux_lemma => decide +kernel
      apply point
      unfold GradeCentre.probe
      apply divide 4 <;> as_aux_lemma => decide +kernel)

end JSP233.GradeTrioRun

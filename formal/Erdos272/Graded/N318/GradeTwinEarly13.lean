module

public import Erdos272.Graded.N318.GradeTwinProbe
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeTwinRun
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

theorem early13 : Early 318 338 13 12 13 :=
  GradeTwin.stop (levels:=[60,75,82,85,87,89,91,94]) (u3:=38) (E:=9) (s:=23) (k:=12) (h:=357) (ρ:=⟨34,3,5⟩)
    [mark 226 1 89,mark 12 2 3,mark 13 2 7,mark 14 2 7,mark 15 2 11,
     mark 16 2 7,mark 17 2 2,pin 225 5 38]
    [mark 226 1 87,mark 11 2 11,mark 12 2 4]
    [88,222,246,263,267,271,275,277,279,280] [3,5,6,7,8,9,10,11] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      iterate 20
        apply chunk 1
        · apply point
          unfold GradeTwin.probe
          apply divide 4 <;> as_aux_lemma => decide +kernel
      apply point
      unfold GradeTwin.probe
      apply divide 4 <;> as_aux_lemma => decide +kernel)

end JSP233.GradeTwinRun

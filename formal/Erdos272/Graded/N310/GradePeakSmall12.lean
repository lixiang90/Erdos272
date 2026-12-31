module

public import Erdos272.Graded.N310.GradePeakProbe
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeQuadRun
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

theorem small12 : Early 310 317 12 6 10 :=
  GradePeak.stop (levels:=[60,75,82,85,87,89,91,94]) (u3:=56) (u4:=38) (E:=9) (s:=27) (k:=10) (h:=383) (ρ:=⟨29,3,5⟩)
    [mark 226 1 116,mark 10 2 5,mark 11 2 12,mark 12 2 5,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 6]
    [mark 226 1 73,mark 10 2 1]
    [125,180,270,275,279,283,285,287,288] [6,9,10] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      iterate 7
        apply chunk 1
        · apply point
          unfold GradePeak.probe
          apply divide 3
          · as_aux_lemma => decide +kernel
          apply divide 3 <;> as_aux_lemma => decide +kernel
      apply point
      unfold GradePeak.probe
      apply divide 3
      · as_aux_lemma => decide +kernel
      apply divide 3 <;> as_aux_lemma => decide +kernel)

end JSP233.GradeQuadRun

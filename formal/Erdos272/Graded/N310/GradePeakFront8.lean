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

theorem front8 : GradeOmit.Front true 290 317 8 7 7 8 7 :=
  GradePeak.stop (levels:=[70,88,94,97,98]) (u3:=189) (u4:=68) (E:=6) (s:=35) (k:=8) (h:=540) (ρ:=⟨10,0,4⟩)
    [mark 226 1 243]
    [mark 226 1 20]
    [269,277,279,281,282] [6,7] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      iterate 27
        apply chunk 1
        · apply point
          unfold GradePeak.probe
          apply divide 4 <;> as_aux_lemma => decide +kernel
      apply point
      unfold GradePeak.probe
      apply divide 4 <;> as_aux_lemma => decide +kernel)

end JSP233.GradeQuadRun

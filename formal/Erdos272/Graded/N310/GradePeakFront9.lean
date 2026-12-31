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

theorem front9 : Early 290 317 9 6 9 :=
  GradePeak.stop (levels:=[70,85,92,95,97,98]) (u3:=259) (u4:=96) (E:=7) (s:=35) (k:=9) (h:=919) (ρ:=⟨18,0,5⟩)
    [mark 226 1 443,mark 7 2 2,mark 8 2 6,mark 9 2 10,mark 10 2 3,
     mark 11 2 11,mark 12 2 5,mark 13 2 7,mark 14 2 7,mark 15 2 11,
     mark 16 2 7,mark 17 2 12]
    [mark 226 1 15,mark 7 2 4]
    [459,554,558,560,562,563] [5,6,7] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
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

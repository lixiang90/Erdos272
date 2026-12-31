module

public import Erdos272.Graded.N339.GradeCentreCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeBridgeRun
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

theorem small14 : Early 318 338 14 6 12 :=
  GradeCentre.stop (E:=10) (s:=24) (k:=11) (h:=350) (ρ:=⟨32,3,5⟩)
    [mark 226 1 89,mark 12 2 3,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 16,mark 13 3 10,pin 225 5 59]
    [mark 226 1 75]
    [111,152,186,269,273,277,281,285,287,289,290] [4,5,7,8,9,10,12] [9,10,11,12,13,14,15,16,17,18,19,20]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      iterate 20
        apply chunk 1
        · apply point
          unfold GradeCentre.probe
          apply divide 3
          · as_aux_lemma => decide +kernel
          apply divide 2 <;> as_aux_lemma => decide +kernel
      apply point
      unfold GradeCentre.probe
      apply divide 3
      · as_aux_lemma => decide +kernel
      apply divide 2 <;> as_aux_lemma => decide +kernel)

end JSP233.GradeBridgeRun

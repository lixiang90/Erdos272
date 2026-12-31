module

public import Erdos272.Graded.N339.GradeCentreCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeDeltaRun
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

theorem at10 : Adjacent 318 338 9 6 :=
  GradeCentre.adjacent (E:=7) (s:=31) (k:=9) (h:=918) (ρ:=⟨18,0,5⟩)
    [mark 226 1 350,mark 8 2 6,mark 9 2 9,mark 10 2 3,mark 11 2 12,
     mark 12 2 5,mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,
     mark 17 2 16,mark 18 2 8,mark 19 2 11,mark 21 2 4,mark 22 2 9,
     mark 23 2 25,mark 24 2 4,pin 225 5 289]
    [mark 226 1 109]
    [349,609,619,623,625,627,628] [5,6,7,8] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      iterate 20
        apply chunk 1
        · apply point; unfold GradeCentre.joint GradeCentre.both;
          simp only [Bool.and_eq_true]; refine ⟨⟨?_,?_⟩,?_⟩;
          all_goals first | (unfold GradeCentre.probe; apply divide 2 <;> as_aux_lemma => decide +kernel) | as_aux_lemma => decide +kernel
      apply point; unfold GradeCentre.joint GradeCentre.both;
      simp only [Bool.and_eq_true]; refine ⟨⟨?_,?_⟩,?_⟩;
      all_goals first | (unfold GradeCentre.probe; apply divide 2 <;> as_aux_lemma => decide +kernel) | as_aux_lemma => decide +kernel)

end JSP233.GradeDeltaRun

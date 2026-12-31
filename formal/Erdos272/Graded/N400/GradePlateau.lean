module

public import Erdos272.Graded.N400.GradeFinal20

@[expose] public section
namespace JSP233.GradeSeries
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem front22 : Early 400 698 22 6 22 :=
  GradeOmit.stop true (s:=34) (k:=22) (h:=468) (ρ:=0)
    [mark 226 1 225,mark 24 2 20,mark 28 2 47,mark 23 3 31,pin 225 5 17] []
    [234,312,351,367,373,387,394,401,406,417,420,429,433,437,441,445,447,449,450] [9,22]
    [13,15,17,18,19,20,23,24,28]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 99 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem front23 : Early 400 698 23 6 23 :=
  GradeOmit.stop true (s:=13) (k:=23) (h:=456) (ρ:=0)
    [mark 226 1 209,mark 25 2 27,mark 29 2 41,mark 24 3 28,pin 225 5 6] []
    [226,303,342,350,366,372,386,393,400,405,416,419,428,432,436,440,444,446,448,449] [23]
    [14,16,17,18,19,20,21,24,25,29]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 99 (apply chunk 3; · as_aux_lemma => decide +kernel)
        decide +kernel)

open StarCompletion FirstSparseCut20258

theorem through20 {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (cap : m≤23) : m≤20 := by
  by_contra! big
  have stop (front : Early 400 698 m 6 m) : False :=
    GradeTier.window (by omega) front (fun h => (big.not_ge h.2).elim) lo hi law bad cut
  apply stop
  rcases (show m=21 ∨ m=22 ∨ m=23 by omega) with rfl|rfl|rfl
  · intro n F z T P v low high
    exact at21.early (by omega) high (F:=F) (c:=z) (T:=T) (P:=P) (v:=v)
  · exact front22
  exact front23

end JSP233.GradeSeries

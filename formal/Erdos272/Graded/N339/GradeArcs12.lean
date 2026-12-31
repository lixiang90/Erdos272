module

public import Erdos272.Graded.N365.GradeOrbitCert
public import Erdos272.Graded.N339.GradeArcsLimit

@[expose] public section
namespace JSP233.GradeArcs
open GradeTier
open GradeRange (chunk)
open RowWindow.Row
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem small12 : Early 354 364 12 6 10 :=
  GradeOrbit.stop (E:=8) (s:=24) (k:=9) (h:=449) (ρ:=25)
    [mark 226 1 141,mark 10 2 6,mark 11 2 12,mark 12 2 6,mark 13 2 7,
     mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 10,pin 225 5 118]
    [mark 226 1 82]
    [151,217,225,317,321,325,327,329,330] [7,8,10] [8,9,10,11,12,13,14,15,16,17,18]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

private def outer12 := [mark 226 1 117,mark 11 2 6,mark 12 2 7,mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 4,pin 225 5 107]
private def inner12 := [mark 226 1 90,mark 10 2 6,mark 11 2 6]
private def fees12 : List ℕ := [119,266,292,296,300,304,306,308,309]
private def ends12 : List ℕ := [8,9,10,11,12,13,14,15,16,17,18]

theorem early12 : Early 354 364 12 11 12 :=
  GradeOrbit.stop (E:=9) (s:=32) (k:=11) (h:=417) (ρ:=28)
    outer12 inner12 fees12 [8,9,10] ends12
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem late11 : Later 354 364 11 :=
  GradeOrbit.lift (E:=9) (s:=32) (k:=11) (h:=417) (ρ:=28)
    outer12 inner12 fees12 ends12
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

private theorem low12 : GradeOmit.Band 354 364 11 11 12 (fun n => (prices 12 n).take 2) :=
  GradeOrbit.certify (a:=354) (high:=364) (o:=12) (m:=11) (t:=11) (l:=12)
    (L:=fun n => (prices 12 n).take 2) (E:=8) (s:=30) (h:=399) (ρ:=25)
    [mark 226 1 161,mark 12 2 6,mark 13 2 7,mark 14 2 7,mark 15 2 11,mark 16 2 7,mark 17 2 2,pin 225 5 101]
    [mark 226 1 37,mark 10 2 6,mark 11 2 12]
    [8,9,10,11,12,13,14,15,16,17] 12 [200,266,274,284,288,292,294,296,297]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

private theorem high12 : GradeOmit.Band 354 364 11 11 12 (fun n => (prices 12 n).drop 2) :=
  GradeOrbit.certify (a:=354) (high:=364) (o:=12) (m:=11) (t:=11) (l:=12)
    (L:=fun n => (prices 12 n).drop 2) (E:=9) (s:=32) (h:=417) (ρ:=28)
    outer12 inner12 ends12 11 fees12
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by iterate 5 (apply chunk 2; · as_aux_lemma => decide +kernel)
        decide +kernel)

theorem middle12 : Terminal 354 364 12 := by
  intro N F c T lo hi law bad cut least b hb
  rw [← List.take_append_drop 2 (prices 12 N),List.mem_append] at hb
  rcases hb with t|t
  · exact low12 lo hi law bad cut least b t
  exact high12 lo hi law bad cut least b t

end JSP233.GradeArcs

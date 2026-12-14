module

public import Erdos272.Certificates.N724.FlankBands

@[expose] public section
namespace JSP233.FlankWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21to21 : List Row :=
  [mark 20 4 5,mark 20 5 5,mark 21 4 20,mark 22 4 8,
   mark 23 4 3,mark 26 3 9,mark 33 2 6,mark 34 2 10,
   mark 40 1 3,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 40,
   mark 48 1 8,pin 225 5 104]
private def layer21to21 : List Row :=
  [mark 23 3 14,mark 24 3 12,mark 25 3 16,mark 26 3 4,
   mark 27 2 24,mark 28 2 8,mark 29 2 28,mark 30 2 9,
   mark 31 2 25,mark 32 2 16,mark 33 2 17,mark 34 1 3,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 9]
private theorem part21to21 : Slice FlankPanel.latest 21 21 16 724 735 :=
  slices FlankPanel.latest (h:=878) (ρ:=62) rows21to21 layer21to21 [12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48]
    20 16 [287,451,603,691] [10,13,14,16,17,18,19,21] [724,725,726,727,728,729,730,731,732,734,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 31 [12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 728 [724,725,726,727,728] [729,730,731,732,734,735] (by exact splitCrowded 725 [724,725] [726,727,728] (by apply splitCrowded 724 [724] [725] <;> decide +kernel) (by exact splitCrowded 726 [726] [727,728] (by decide +kernel) (by apply splitCrowded 727 [727] [728] <;> decide +kernel))) (by exact splitCrowded 731 [729,730,731] [732,734,735] (by exact splitCrowded 729 [729] [730,731] (by decide +kernel) (by apply splitCrowded 730 [730] [731] <;> decide +kernel)) (by exact splitCrowded 732 [732] [734,735] (by decide +kernel) (by apply splitCrowded 734 [734] [735] <;> decide +kernel))))

private def rows21to22 : List Row :=
  [mark 21 5 6,mark 22 4 3,mark 25 3 12,mark 26 3 12,
   mark 31 2 6,mark 32 2 16,pin 225 5 72]
private def layer21to22 : List Row :=
  [mark 21 4 10,mark 22 4 7,mark 23 3 20,mark 24 3 9,
   mark 25 3 7,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 30 1 3,mark 31 2 24,mark 32 1 1,mark 33 1 22,
   mark 34 1 12,mark 35 1 34,mark 36 1 18,mark 37 1 22,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 14]
private theorem part21to22 : Slice FlankPanel.latest 21 22 20 724 735 :=
  slices FlankPanel.latest (h:=761) (ρ:=71) rows21to22 layer21to22 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    21 20 [81] [15,20,21] [729,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band21 : FiniteCuts19227.Band 21 21 724 735 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part21to21 part21to22

end JSP233.FlankWindow

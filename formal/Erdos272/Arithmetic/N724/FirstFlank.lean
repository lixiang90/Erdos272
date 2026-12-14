module

public import Erdos272.Certificates.N724.FlankBands

@[expose] public section
namespace JSP233.FlankWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18to18 : List Row :=
  [mark 17 4 16,mark 18 4 8,mark 19 4 10,mark 20 4 10,
   mark 21 3 19,mark 21 4 2,mark 22 3 8,mark 23 3 18,
   mark 24 3 12,mark 25 3 16,mark 26 3 12,mark 27 3 8,
   mark 28 2 10,mark 35 1 6,mark 35 2 5,mark 37 1 6,
   mark 38 1 16,mark 41 1 8,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 48 1 20,mark 49 1 30,
   mark 51 1 50,mark 52 1 18,pin 225 5 185]
private def layer18to18 : List Row :=
  [mark 27 2 13,mark 29 2 30,mark 30 2 3,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 23,
   mark 36 1 12,mark 36 2 6,mark 37 2 17,mark 39 1 38,
   mark 40 1 12,mark 41 1 33,mark 46 1 16,mark 47 1 40,
   mark 50 1 24,mark 53 1 38,mark 54 1 24,mark 55 1 19]
private theorem part18to18 : Slice FlankPanel.latest 18 18 13 724 735 :=
  slices FlankPanel.latest (h:=1156) (ρ:=44) rows18to18 layer18to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    17 13 [311,596,869,921] [9,12,13,14,15,16,17,18] [724,725,726,727,728,729,730,731,732,734,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 43 [31,32,33,34,35,36,37,38,39,40,41,42] [43,44,45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 728 [724,725,726,727,728] [729,730,731,732,734,735] (by exact splitCrowded 725 [724,725] [726,727,728] (by apply splitCrowded 724 [724] [725] <;> decide +kernel) (by exact splitCrowded 726 [726] [727,728] (by decide +kernel) (by apply splitCrowded 727 [727] [728] <;> decide +kernel))) (by exact splitCrowded 731 [729,730,731] [732,734,735] (by exact splitCrowded 729 [729] [730,731] (by decide +kernel) (by apply splitCrowded 730 [730] [731] <;> decide +kernel)) (by exact splitCrowded 732 [732] [734,735] (by decide +kernel) (by apply splitCrowded 734 [734] [735] <;> decide +kernel))))

private def rows18to19 : List Row :=
  [mark 19 4 10,mark 26 3 12,mark 27 2 11,mark 27 3 3,
   mark 29 2 11,pin 225 5 157]
private def layer18to19 : List Row :=
  [mark 18 4 15,mark 20 4 10,mark 21 3 6,mark 21 4 14,
   mark 22 3 8,mark 23 3 18,mark 24 3 12,mark 25 3 16,
   mark 27 3 10,mark 28 2 10,mark 29 2 17,mark 30 2 5,
   mark 31 2 29,mark 32 2 16,mark 33 2 20,mark 34 2 14,
   mark 35 1 5,mark 35 2 29,mark 36 1 12,mark 36 2 6,
   mark 37 1 19,mark 37 2 3,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 51 1 50,
   mark 52 1 18,mark 53 1 19]
private theorem part18to19 : Slice FlankPanel.latest 18 19 17 724 735 :=
  slices FlankPanel.latest (h:=1073) (ρ:=51) rows18to19 layer18to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
    18 17 [60] [13,16,17,18] [725,727,729,731,734,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] (by decide +kernel) (by apply splitCells 42 [31,32,33,34,35,36,37,38,39,40,41] [42,43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 729 [725,727,729] [731,734,735] (by apply splitCrowded 725 [725] [727,729] <;> decide +kernel) (by apply splitCrowded 731 [731] [734,735] <;> decide +kernel))

theorem band18 : FiniteCuts19227.Band 18 18 724 735 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.FlankWindow

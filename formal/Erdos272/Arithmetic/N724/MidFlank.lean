module

public import Erdos272.Certificates.N724.FlankBands

@[expose] public section
namespace JSP233.FlankWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19to19 : List Row :=
  [mark 18 4 15,mark 19 4 10,mark 20 4 10,mark 21 3 6,
   mark 21 4 13,mark 22 3 8,mark 23 3 16,mark 24 3 12,
   mark 25 3 16,mark 26 3 12,mark 27 3 12,mark 29 2 28,
   mark 31 2 29,mark 32 2 16,mark 34 2 14,mark 35 1 4,
   mark 35 2 13,mark 36 1 12,mark 36 2 6,mark 37 1 22,
   mark 37 2 1,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 43 1 9,mark 47 1 40,mark 51 1 50,pin 225 5 156]
private def layer19to19 : List Row :=
  [mark 23 3 3,mark 27 2 12,mark 28 2 10,mark 30 2 5,
   mark 33 2 20,mark 35 2 16,mark 41 1 40,mark 42 1 20,
   mark 43 1 13,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 52 1 18,
   mark 53 1 14]
private theorem part19to19 : Slice FlankPanel.latest 19 19 14 724 735 :=
  slices FlankPanel.latest (h:=1067) (ρ:=51) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
    17 14 [263,419,733,852] [9,12,14,15,16,17,18,19] [724,725,726,727,728,729,730,731,732,734,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] (by decide +kernel) (by apply splitCells 42 [31,32,33,34,35,36,37,38,39,40,41] [42,43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 728 [724,725,726,727,728] [729,730,731,732,734,735] (by exact splitCrowded 725 [724,725] [726,727,728] (by apply splitCrowded 724 [724] [725] <;> decide +kernel) (by exact splitCrowded 726 [726] [727,728] (by decide +kernel) (by apply splitCrowded 727 [727] [728] <;> decide +kernel))) (by exact splitCrowded 731 [729,730,731] [732,734,735] (by exact splitCrowded 729 [729] [730,731] (by decide +kernel) (by apply splitCrowded 730 [730] [731] <;> decide +kernel)) (by exact splitCrowded 732 [732] [734,735] (by decide +kernel) (by apply splitCrowded 734 [734] [735] <;> decide +kernel))))

private def rows19to20 : List Row :=
  [mark 19 5 5,mark 21 4 1,mark 22 4 9,mark 23 3 13,
   mark 23 4 2,mark 34 2 13,pin 225 5 125]
private def layer19to20 : List Row :=
  [mark 19 4 4,mark 20 4 10,mark 21 4 19,mark 23 3 3,
   mark 24 3 11,mark 25 3 17,mark 26 3 12,mark 27 2 3,
   mark 27 3 17,mark 28 2 10,mark 29 2 31,mark 30 1 2,
   mark 30 2 2,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 3,mark 35 1 18,mark 35 2 16,mark 36 1 18,
   mark 37 1 22,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 12]
private theorem part19to20 : Slice FlankPanel.latest 19 20 18 724 735 :=
  slices FlankPanel.latest (h:=968) (ρ:=53) rows19to20 layer19to20 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
    19 18 [64] [13,17,18,19] [726,729,732,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] (by decide +kernel) (by apply splitCells 41 [31,32,33,34,35,36,37,38,39,40] [41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 729 [726,729] [732,735] <;> decide +kernel)

theorem band19 : FiniteCuts19227.Band 19 19 724 735 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.FlankWindow

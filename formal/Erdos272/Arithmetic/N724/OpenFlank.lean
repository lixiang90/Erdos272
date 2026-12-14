module

public import Erdos272.Certificates.N724.FlankBands

@[expose] public section
namespace JSP233.FlankWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16to16 : List Row :=
  [mark 15 4 11,mark 16 4 7,mark 17 3 17,mark 18 3 4,
   mark 19 3 14,mark 20 3 10,mark 21 3 12,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 2 6,mark 25 3 14,
   mark 26 2 11,mark 27 1 5,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 30 1 4,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 1 12,
   mark 36 2 6,mark 37 1 6,mark 37 2 17,mark 38 1 16,
   mark 39 1 38,mark 41 1 40,mark 42 1 20,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 48 1 20,mark 50 1 24,
   mark 51 1 50,mark 53 1 38,mark 54 1 24,mark 55 1 2,
   mark 56 1 28,pin 225 5 270]
private def layer16to16 : List Row :=
  [mark 35 1 6,mark 40 1 12,mark 43 1 22,mark 47 1 40,
   mark 49 1 30,mark 52 1 18,mark 55 1 32,mark 57 1 53]
private theorem part16to16 : Slice FlankPanel.latest 16 16 11 724 735 :=
  slices FlankPanel.latest (h:=1326) (ρ:=33) rows16to16 layer16to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    15 11 [450,879,994,1022] [10,12,13,14,15,16] [725,727,729,731,733,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 44 [31,32,33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 729 [725,727,729] [731,733,735] (by apply splitCrowded 725 [725] [727,729] <;> decide +kernel) (by apply splitCrowded 731 [731] [733,735] <;> decide +kernel))

private def rows16to17 : List Row :=
  [mark 16 4 6,mark 17 4 16,mark 18 4 8,mark 23 3 3,
   mark 24 3 12,mark 25 3 16,mark 28 2 10,mark 29 2 15,
   mark 33 2 19,mark 34 2 15,mark 37 1 10,mark 42 1 20,
   mark 49 1 30,mark 51 1 20,pin 225 5 237]
private def layer16to17 : List Row :=
  [mark 19 3 9,mark 20 3 10,mark 21 3 20,mark 22 3 8,
   mark 23 3 15,mark 25 2 1,mark 26 2 12,mark 27 2 23,
   mark 29 2 14,mark 30 2 4,mark 31 2 30,mark 32 2 16,
   mark 35 1 5,mark 35 2 28,mark 36 1 12,mark 36 2 6,
   mark 37 2 12,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 20,mark 50 1 24,
   mark 51 1 31,mark 52 1 18,mark 53 1 38,mark 54 1 24,
   mark 55 1 34,mark 56 1 28,mark 57 1 10]
private theorem part16to17 : Slice FlankPanel.latest 16 17 15 724 735 :=
  slices FlankPanel.latest (h:=1251) (ρ:=34) rows16to17 layer16to17 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    16 15 [129] [12,15,16] [724,725,726,727,728,729,730,731,732,733,734,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 45 [32,33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 729 [724,725,726,727,728,729] [730,731,732,733,734,735] (by exact splitCrowded 726 [724,725,726] [727,728,729] (by apply splitCrowded 724 [724] [725,726] <;> decide +kernel) (by apply splitCrowded 727 [727] [728,729] <;> decide +kernel)) (by exact splitCrowded 732 [730,731,732] [733,734,735] (by apply splitCrowded 730 [730] [731,732] <;> decide +kernel) (by apply splitCrowded 733 [733] [734,735] <;> decide +kernel)))

theorem band16 : FiniteCuts19227.Band 16 16 724 735 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part16to16 part16to17

end JSP233.FlankWindow

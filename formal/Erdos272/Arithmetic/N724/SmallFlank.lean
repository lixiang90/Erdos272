module

public import Erdos272.Certificates.N724.FlankBands

@[expose] public section
namespace JSP233.FlankWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows15to15 : List Row :=
  [mark 14 3 8,mark 15 3 14,mark 16 3 6,mark 17 3 16,
   mark 18 3 8,mark 19 3 10,mark 20 3 10,mark 21 3 16,
   mark 22 3 9,mark 23 2 9,mark 23 3 12,mark 24 2 8,
   mark 25 2 20,mark 26 2 11,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 30 1 4,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 1 6,mark 35 2 28,
   mark 36 1 12,mark 36 2 6,mark 37 1 5,mark 37 2 18,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 44 1 22,mark 46 1 16,mark 49 1 30,mark 50 1 24,
   mark 51 1 50,mark 52 1 18,mark 53 1 38,mark 54 1 24,
   mark 55 1 34,mark 56 1 27,mark 57 1 56,mark 59 1 58,
   mark 60 1 24,pin 225 5 335]
private def layer15to15 : List Row :=
  [mark 42 1 20,mark 43 1 22,mark 45 1 44,mark 47 1 40,
   mark 48 1 20,mark 56 1 1,mark 58 1 16]
private theorem part15to15 : Slice FlankPanel.latest 15 15 10 724 735 :=
  slices FlankPanel.latest (h:=1459) (ρ:=0) rows15to15 layer15to15 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60]
    14 10 [560,971,1090,1094] [10,12,13,15] [726,729,732,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] (by decide +kernel) (by apply splitCells 45 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 729 [726,729] [732,735] <;> decide +kernel)

private def rows15to16 : List Row :=
  [mark 23 3 17,mark 24 2 2,mark 27 1 5,mark 27 2 14,
   mark 45 1 10,pin 225 5 295]
private def layer15to16 : List Row :=
  [mark 15 3 10,mark 16 3 8,mark 17 3 17,mark 18 3 4,
   mark 19 3 14,mark 20 3 10,mark 21 3 12,mark 22 3 9,
   mark 23 3 9,mark 24 3 2,mark 25 2 20,mark 26 2 11,
   mark 27 2 5,mark 28 2 10,mark 29 2 33,mark 30 1 4,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 1 6,mark 35 2 28,mark 36 1 12,mark 36 2 6,
   mark 37 1 16,mark 37 2 6,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 34,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 51 1 50,
   mark 52 1 18,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 56 1 28,mark 57 1 56,mark 58 1 1]
private theorem part15to16 : Slice FlankPanel.latest 15 16 14 724 735 :=
  slices FlankPanel.latest (h:=1355) (ρ:=33) rows15to16 layer15to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    15 14 [56] [12,14,15] [726,729,732,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide +kernel) (by apply splitCells 45 [31,32,33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 729 [726,729] [732,735] <;> decide +kernel)

theorem band15 : FiniteCuts19227.Band 15 15 724 735 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part15to15 part15to16

end JSP233.FlankWindow

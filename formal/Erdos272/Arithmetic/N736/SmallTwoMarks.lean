module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows15to15 : List Row :=
  [mark 14 3 8,mark 15 3 14,mark 16 3 6,mark 17 3 16,
   mark 18 3 8,mark 19 3 10,mark 20 3 10,mark 21 3 16,
   mark 22 3 9,mark 23 2 8,mark 23 3 13,mark 24 2 8,
   mark 25 2 20,mark 26 2 11,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 30 1 4,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 1 12,
   mark 36 2 6,mark 37 2 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 47 1 40,mark 49 1 30,mark 51 1 46,
   mark 52 1 18,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 56 1 28,mark 57 1 56,mark 58 1 16,mark 59 1 58,
   pin 225 5 339]
private def layer15to15 : List Row :=
  [mark 35 1 6,mark 45 1 44,mark 46 1 16,mark 48 1 20,
   mark 50 1 24,mark 51 1 5,mark 60 1 30]
private theorem part15to15 : Slice ChainPanel.latest 15 15 10 736 749 :=
  slices ChainPanel.latest (h:=1475) (ρ:=6) rows15to15 layer15to15 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60]
    14 10 [586,982,1102,1106] [10,12,13,15] [738,741,744,748,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] (by decide +kernel) (by apply splitCells 45 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 741 [738,741] [744,748,749] (by decide +kernel) (by apply splitCrowded 744 [744] [748,749] <;> decide +kernel))

private def rows15to16 : List Row :=
  [mark 23 3 17,mark 27 1 4,mark 27 2 16,mark 48 1 10,
   pin 225 5 302]
private def layer15to16 : List Row :=
  [mark 15 3 10,mark 16 3 8,mark 17 3 17,mark 18 3 4,
   mark 19 3 14,mark 20 3 10,mark 21 3 12,mark 22 3 9,
   mark 23 3 8,mark 24 3 4,mark 25 2 20,mark 25 3 1,
   mark 26 2 11,mark 27 2 3,mark 28 2 10,mark 29 2 33,
   mark 30 1 4,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 1 6,mark 35 2 28,mark 36 1 12,
   mark 36 2 6,mark 37 1 10,mark 37 2 13,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 48 1 10,mark 49 1 30,mark 50 1 24,
   mark 51 1 50,mark 52 1 18,mark 53 1 38,mark 54 1 24,
   mark 55 1 34,mark 56 1 28,mark 57 1 56,mark 58 1 16,
   mark 59 1 6]
private theorem part15to16 : Slice ChainPanel.latest 15 16 14 736 749 :=
  slices ChainPanel.latest (h:=1383) (ρ:=33) rows15to16 layer15to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    15 14 [57] [12,14,15] [737,740,743,746,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 45 [31,32,33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 740 [737,740] [743,746,749] (by decide +kernel) (by apply splitCrowded 743 [743] [746,749] <;> decide +kernel))

theorem band15 : FiniteCuts19227.Band 15 15 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part15to15 part15to16

end JSP233.TwoMarksWindow

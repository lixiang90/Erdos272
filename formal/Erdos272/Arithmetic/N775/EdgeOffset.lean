module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17to17 : List Row :=
  [mark 16 4 14,mark 17 4 17,mark 18 4 4,mark 19 4 19,
   mark 20 4 6,mark 21 4 11,mark 22 3 6,mark 22 4 3,
   mark 23 3 25,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 29,mark 31 2 30,
   mark 33 2 19,mark 36 2 6,mark 38 2 17,mark 39 2 13,
   mark 41 2 48,mark 43 1 35,mark 44 1 18,mark 45 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 56 1 20,
   mark 58 1 27,mark 59 1 70,mark 61 1 47,mark 62 1 29,
   mark 65 1 59,mark 66 1 5,pin 225 5 291]
private def layer17to17 : List Row :=
  [mark 29 2 4,mark 32 2 16,mark 34 2 15,mark 35 2 28,
   mark 37 2 36,mark 39 2 13,mark 40 2 12,mark 42 2 1,
   mark 43 2 9,mark 46 1 21,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 57 1 35,mark 61 1 13,mark 63 1 33,mark 64 1 32,
   mark 67 1 12]
private theorem part17to17 : Slice ChainPanel.latest 17 17 12 775 799 :=
  slices ChainPanel.latest (h:=1632) (ρ:=52) rows17to17 layer17to17 [10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    16 12 [490,954,1224,1300] [10,13,14,15,16,17] [776,778,780,782,784,786,789,792,795,798,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 50 [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 784 [776,778,780,782,784] [786,789,792,795,798,799] (by exact splitCrowded 778 [776,778] [780,782,784] (by apply splitCrowded 776 [776] [778] <;> decide +kernel) (by exact splitCrowded 780 [780] [782,784] (by decide +kernel) (by apply splitCrowded 782 [782] [784] <;> decide +kernel))) (by exact splitCrowded 792 [786,789,792] [795,798,799] (by exact splitCrowded 786 [786] [789,792] (by decide +kernel) (by apply splitCrowded 789 [789] [792] <;> decide +kernel)) (by exact splitCrowded 795 [795] [798,799] (by decide +kernel) (by apply splitCrowded 798 [798] [799] <;> decide +kernel))))

private def rows17to18 : List Row :=
  [mark 21 4 3,mark 27 3 15,mark 38 2 17,mark 40 2 6,
   pin 225 5 254]
private def layer17to18 : List Row :=
  [mark 17 4 16,mark 18 4 12,mark 19 4 19,mark 20 4 6,
   mark 21 3 3,mark 21 4 6,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 4,
   mark 28 3 10,mark 29 2 14,mark 29 3 18,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 39 2 26,mark 40 2 6,
   mark 41 1 28,mark 41 2 21,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 63 1 22]
private theorem part17to18 : Slice ChainPanel.latest 17 18 16 775 799 :=
  slices ChainPanel.latest (h:=1484) (ρ:=60) rows17to18 layer17to18 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    17 16 [60] [13,16,17] [776,778,780,782,784,786,789,792,795,798,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] (by decide +kernel) (by apply splitCells 48 [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 784 [776,778,780,782,784] [786,789,792,795,798,799] (by apply splitCrowded 778 [776,778] [780,782,784] <;> decide +kernel) (by apply splitCrowded 792 [786,789,792] [795,798,799] <;> decide +kernel))

theorem band17 : FiniteCuts19227.Band 17 17 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part17to17 part17to18

end JSP233.OffsetWindow

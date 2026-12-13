module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16to16 : List Row :=
  [mark 15 4 12,mark 16 4 8,mark 17 4 18,mark 18 4 3,
   mark 19 3 15,mark 19 4 4,mark 20 3 6,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 2 20,
   mark 29 3 13,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 1 37,mark 43 2 5,mark 44 1 18,
   mark 45 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 57 1 31,mark 59 1 70,mark 62 1 29,mark 63 1 33,
   mark 66 1 5,mark 67 1 67,mark 68 1 8,pin 225 5 351]
private def layer16to16 : List Row :=
  [mark 46 1 21,mark 50 1 15,mark 55 1 42,mark 56 1 20,
   mark 57 1 5,mark 58 1 27,mark 61 1 60,mark 64 1 32,
   mark 65 1 59]
private theorem part16to16 : Slice ChainPanel.latest 16 16 11 775 799 :=
  slices ChainPanel.latest (h:=1745) (ρ:=42) rows16to16 layer16to16 [11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68]
    15 11 [591,1163,1308,1364] [10,12,13,14,16] [776,779,782,785,788,792,796,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] (by decide +kernel) (by apply splitCells 50 [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 785 [776,779,782,785] [788,792,796,799] (by apply splitCrowded 779 [776,779] [782,785] <;> decide +kernel) (by apply splitCrowded 792 [788,792] [796,799] <;> decide +kernel))

private def rows16to17 : List Row :=
  [mark 16 4 15,mark 17 4 17,mark 18 4 4,mark 19 4 19,
   mark 20 4 6,mark 21 4 11,mark 22 4 4,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 3,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 37 2 36,mark 41 2 48,mark 42 2 1,
   mark 43 1 6,mark 43 2 1,mark 44 1 18,mark 46 1 21,
   mark 49 1 46,mark 50 1 15,mark 53 1 60,mark 54 1 9,
   mark 56 1 20,mark 63 1 33,mark 64 1 32,pin 225 5 296]
private def layer16to17 : List Row :=
  [mark 22 3 4,mark 29 2 1,mark 29 3 30,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 43 1 20,mark 43 2 16,mark 45 1 21,
   mark 47 1 53,mark 48 1 8,mark 51 1 32,mark 52 1 22,
   mark 55 1 42,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 65 1 59,mark 66 1 5,
   mark 67 1 34]
private theorem part16to17 : Slice ChainPanel.latest 16 17 15 775 799 :=
  slices ChainPanel.latest (h:=1659) (ρ:=52) rows16to17 layer16to17 [10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    16 15 [312] [12,15,16] [776,778,780,782,784,786,789,792,795,798,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 49 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 784 [776,778,780,782,784] [786,789,792,795,798,799] (by exact splitCrowded 778 [776,778] [780,782,784] (by decide +kernel) (by apply splitCrowded 780 [780] [782,784] <;> decide +kernel)) (by exact splitCrowded 792 [786,789,792] [795,798,799] (by apply splitCrowded 786 [786] [789,792] <;> decide +kernel) (by apply splitCrowded 795 [795] [798,799] <;> decide +kernel)))

theorem band16 : FiniteCuts19227.Band 16 16 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part16to16 part16to17

end JSP233.OffsetWindow

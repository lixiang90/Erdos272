module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows15to15 : List Row :=
  [mark 14 3 7,mark 15 3 14,mark 16 3 6,mark 17 3 16,
   mark 18 3 8,mark 19 3 10,mark 20 3 10,mark 21 3 17,
   mark 22 3 9,mark 23 3 20,mark 24 3 9,mark 25 2 8,
   mark 25 3 11,mark 26 2 12,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 1 4,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 1 12,mark 39 2 26,
   mark 40 2 12,mark 41 1 32,mark 41 2 8,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 40,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 18,
   mark 53 1 38,mark 54 1 24,mark 55 1 34,mark 56 1 28,
   mark 59 1 39,mark 61 1 34,mark 62 1 32,mark 63 1 46,
   mark 64 1 20,mark 65 1 64,mark 66 1 32,mark 67 1 8,
   pin 225 5 416]
private def layer15to15 : List Row :=
  [mark 35 1 3,mark 42 1 20,mark 48 1 20,mark 57 1 56,
   mark 58 1 16,mark 59 1 20,mark 60 1 30]
private theorem part15to15 : Slice ChainPanel.latest 15 15 10 764 774 :=
  slices ChainPanel.latest (h:=1782) (ρ:=0) rows15to15 layer15to15 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67]
    14 10 [719,1185,1332,1336] [11,15] [765,768,770,773,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 49 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 768 [765,768] [770,773,774] (by decide +kernel) (by apply splitCrowded 770 [770] [773,774] <;> decide +kernel))

private def rows15to16 : List Row :=
  [mark 21 3 13,mark 28 1 3,mark 28 2 10,pin 225 5 372]
private def layer15to16 : List Row :=
  [mark 15 3 11,mark 16 3 8,mark 17 3 16,mark 18 3 5,
   mark 19 3 13,mark 20 3 10,mark 22 3 9,mark 23 3 24,
   mark 24 3 5,mark 25 3 20,mark 26 2 10,mark 26 3 1,
   mark 27 2 19,mark 29 2 33,mark 31 1 5,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 1 3,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 1 15,mark 39 2 24,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 20,mark 49 1 30,
   mark 50 1 24,mark 51 1 50,mark 52 1 18,mark 53 1 38,
   mark 54 1 24,mark 55 1 34,mark 56 1 28,mark 57 1 56,
   mark 58 1 16,mark 59 1 58,mark 60 1 30,mark 61 1 34,
   mark 62 1 32,mark 63 1 46,mark 64 1 3]
private theorem part15to16 : Slice ChainPanel.latest 15 16 14 764 774 :=
  slices ChainPanel.latest (h:=1650) (ρ:=33) rows15to16 layer15to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64]
    15 14 [45] [12,14,15] [767,771,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64] (by decide +kernel) (by apply splitCells 48 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 767 [767] [771,774] <;> decide +kernel)

theorem band15 : FiniteCuts19227.Band 15 15 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part15to15 part15to16

end JSP233.BalanceWindow

module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17to17 : List Row :=
  [mark 16 4 8,mark 17 4 16,mark 18 4 8,mark 19 4 10,
   mark 20 4 10,mark 21 4 19,mark 22 3 8,mark 22 4 2,
   mark 23 3 18,mark 24 3 11,mark 25 3 17,mark 26 3 12,
   mark 27 3 21,mark 28 3 10,mark 29 3 25,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 39 1 4,mark 41 2 26,mark 42 1 19,mark 42 2 1,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 51 1 50,
   mark 52 1 18,mark 53 1 38,mark 55 1 34,mark 56 1 28,
   mark 58 1 16,mark 60 1 30,mark 61 1 34,mark 63 1 46,
   mark 65 1 15,pin 225 5 285]
private def layer17to17 : List Row :=
  [mark 29 2 6,mark 30 1 2,mark 30 2 2,mark 31 2 30,
   mark 32 2 16,mark 35 1 3,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 22,mark 43 1 22,mark 44 1 22,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 54 1 24,
   mark 57 1 56,mark 59 1 58,mark 62 1 32,mark 64 1 20,
   mark 65 1 4]
private theorem part17to17 : Slice ChainPanel.latest 17 17 12 764 774 :=
  slices ChainPanel.latest (h:=1603) (ρ:=37) rows17to17 layer17to17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65]
    16 12 [480,936,1195,1274] [10,13,14,15,16,17] [764,765,767,768,770,772,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65] (by decide +kernel) (by apply splitCells 48 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 767 [764,765,767] [768,770,772,774] (by exact splitCrowded 764 [764] [765,767] (by decide +kernel) (by apply splitCrowded 765 [765] [767] <;> decide +kernel)) (by exact splitCrowded 770 [768,770] [772,774] (by apply splitCrowded 768 [768] [770] <;> decide +kernel) (by apply splitCrowded 772 [772] [774] <;> decide +kernel)))

private def rows17to18 : List Row :=
  [mark 17 4 1,mark 24 3 12,mark 39 2 18,pin 225 5 247]
private def layer17to18 : List Row :=
  [mark 17 4 16,mark 18 4 8,mark 19 4 10,mark 20 4 10,
   mark 21 3 4,mark 21 4 16,mark 22 3 8,mark 23 3 18,
   mark 25 3 16,mark 26 3 12,mark 27 3 22,mark 28 3 10,
   mark 29 2 15,mark 29 3 14,mark 30 1 1,mark 30 2 3,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 1 3,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 1 12,mark 39 2 9,mark 40 2 12,
   mark 41 1 30,mark 41 2 10,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 51 1 50,
   mark 52 1 18,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 56 1 28,mark 57 1 56,mark 58 1 16,mark 59 1 58,
   mark 60 1 30,mark 61 1 29]
private theorem part17to18 : Slice ChainPanel.latest 17 18 16 764 774 :=
  slices ChainPanel.latest (h:=1450) (ρ:=44) rows17to18 layer17to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]
    17 16 [50] [13,16,17] [765,767,769,771,773,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61] (by decide +kernel) (by apply splitCells 46 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 769 [765,767,769] [771,773,774] <;> decide +kernel)

theorem band17 : FiniteCuts19227.Band 17 17 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part17to17 part17to18

end JSP233.BalanceWindow

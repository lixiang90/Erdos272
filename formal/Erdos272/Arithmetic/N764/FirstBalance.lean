module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18to18 : List Row :=
  [mark 17 4 16,mark 18 4 8,mark 19 4 10,mark 20 4 10,
   mark 21 3 8,mark 21 4 11,mark 22 3 8,mark 23 3 18,
   mark 24 3 12,mark 25 3 16,mark 26 3 12,mark 27 3 23,
   mark 28 3 9,mark 32 2 16,mark 33 2 1,mark 34 2 15,
   mark 35 1 2,mark 36 2 6,mark 38 2 17,mark 39 2 15,
   mark 40 1 12,mark 42 1 12,mark 43 1 22,mark 44 1 22,
   mark 47 1 40,mark 48 1 20,mark 51 1 50,mark 53 1 38,
   mark 54 1 24,mark 55 1 34,mark 57 1 56,pin 225 5 225]
private def layer18to18 : List Row :=
  [mark 28 2 1,mark 29 2 29,mark 30 2 4,mark 31 2 30,
   mark 33 2 18,mark 35 2 28,mark 37 2 36,mark 39 1 24,
   mark 41 1 40,mark 42 1 9,mark 45 1 44,mark 46 1 16,
   mark 49 1 30,mark 50 1 24,mark 52 1 18,mark 56 1 28,
   mark 58 1 16,mark 59 1 28]
private theorem part18to18 : Slice ChainPanel.latest 18 18 13 764 774 :=
  slices ChainPanel.latest (h:=1338) (ρ:=43) rows18to18 layer18to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    17 13 [381,742,1002,1063] [10,13,14,15,16,17,18] [764,765,766,768,770,772,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 45 [31,32,33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 766 [764,765,766] [768,770,772,774] (by exact splitCrowded 764 [764] [765,766] (by decide +kernel) (by apply splitCrowded 765 [765] [766] <;> decide +kernel)) (by exact splitCrowded 770 [768,770] [772,774] (by apply splitCrowded 768 [768] [770] <;> decide +kernel) (by apply splitCrowded 772 [772] [774] <;> decide +kernel)))

private def rows18to19 : List Row :=
  [mark 21 4 10,mark 27 3 13,mark 35 2 22,pin 225 5 197]
private def layer18to19 : List Row :=
  [mark 18 4 14,mark 19 4 10,mark 20 4 10,mark 21 4 10,
   mark 22 3 7,mark 23 3 18,mark 24 3 12,mark 25 3 16,
   mark 26 3 12,mark 27 3 13,mark 28 2 3,mark 28 3 5,
   mark 29 2 28,mark 30 2 7,mark 31 2 27,mark 32 2 16,
   mark 33 2 22,mark 34 2 12,mark 35 1 2,mark 35 2 9,
   mark 36 2 6,mark 37 2 36,mark 38 1 5,mark 38 2 11,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 48 1 20,mark 49 1 30,mark 50 1 24,
   mark 51 1 50,mark 52 1 18,mark 53 1 38,mark 54 1 24,
   mark 55 1 34,mark 56 1 28,mark 57 1 25]
private theorem part18to19 : Slice ChainPanel.latest 18 19 17 764 774 :=
  slices ChainPanel.latest (h:=1242) (ρ:=50) rows18to19 layer18to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    18 17 [60] [13,16,17,18] [764,765,767,768,770,772,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 44 [31,32,33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 767 [764,765,767] [768,770,772,774] (by apply splitCrowded 764 [764] [765,767] <;> decide +kernel) (by apply splitCrowded 770 [768,770] [772,774] <;> decide +kernel))

theorem band18 : FiniteCuts19227.Band 18 18 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.BalanceWindow

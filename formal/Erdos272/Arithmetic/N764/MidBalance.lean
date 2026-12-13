module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19to19 : List Row :=
  [mark 18 4 11,mark 19 4 10,mark 20 4 10,mark 21 4 20,
   mark 22 3 7,mark 23 3 18,mark 24 3 12,mark 25 3 16,
   mark 26 3 12,mark 27 3 26,mark 35 2 25,mark 39 1 38,
   mark 41 1 14,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 49 1 30,mark 51 1 50,mark 52 1 18,
   pin 225 5 184]
private def layer19to19 : List Row :=
  [mark 28 2 8,mark 29 2 28,mark 30 2 9,mark 31 2 25,
   mark 32 2 16,mark 33 2 22,mark 34 2 12,mark 35 2 9,
   mark 36 1 6,mark 36 2 6,mark 37 2 28,mark 38 1 16,
   mark 40 1 12,mark 41 1 27,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 50 1 24,mark 53 1 38,mark 54 1 24,
   mark 55 1 34,mark 56 1 5]
private theorem part19to19 : Slice ChainPanel.latest 19 19 14 764 774 :=
  slices ChainPanel.latest (h:=1177) (ρ:=46) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    18 14 [317,610,878,937] [10,13,14,15,16,17,18,19] [764,765,766,767,768,769,770,771,772,773,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 44 [31,32,33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 768 [764,765,766,767,768] [769,770,771,772,773,774] (by exact splitCrowded 765 [764,765] [766,767,768] (by apply splitCrowded 764 [764] [765] <;> decide +kernel) (by exact splitCrowded 766 [766] [767,768] (by decide +kernel) (by apply splitCrowded 767 [767] [768] <;> decide +kernel))) (by exact splitCrowded 771 [769,770,771] [772,773,774] (by exact splitCrowded 769 [769] [770,771] (by decide +kernel) (by apply splitCrowded 770 [770] [771] <;> decide +kernel)) (by exact splitCrowded 772 [772] [773,774] (by decide +kernel) (by apply splitCrowded 773 [773] [774] <;> decide +kernel))))

private def rows19to20 : List Row :=
  [mark 19 4 9,mark 27 3 11,mark 28 2 5,mark 28 3 2,
   mark 30 2 2,mark 36 2 6,pin 225 5 156]
private def layer19to20 : List Row :=
  [mark 20 4 10,mark 21 4 19,mark 22 4 9,mark 23 3 18,
   mark 24 3 11,mark 25 3 17,mark 26 3 12,mark 27 3 11,
   mark 28 2 3,mark 29 2 31,mark 30 1 2,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 1 6,
   mark 35 2 28,mark 36 1 12,mark 37 1 15,mark 37 2 7,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 20,mark 49 1 30,
   mark 50 1 24,mark 51 1 50,mark 52 1 18,mark 53 1 24]
private theorem part19to20 : Slice ChainPanel.latest 19 20 18 764 774 :=
  slices ChainPanel.latest (h:=1079) (ρ:=53) rows19to20 layer19to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
    19 18 [63] [14,17,18,19] [765,767,769,771,773,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] (by decide +kernel) (by apply splitCells 43 [32,33,34,35,36,37,38,39,40,41,42] [43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 769 [765,767,769] [771,773,774] (by apply splitCrowded 765 [765] [767,769] <;> decide +kernel) (by apply splitCrowded 771 [771] [773,774] <;> decide +kernel))

theorem band19 : FiniteCuts19227.Band 19 19 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.BalanceWindow

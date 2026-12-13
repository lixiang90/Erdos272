module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21to21 : List Row :=
  [mark 20 4 7,mark 20 5 3,mark 21 4 20,mark 22 4 8,
   mark 23 3 12,mark 23 4 6,mark 24 3 5,mark 37 1 22,
   mark 39 1 38,mark 40 1 11,mark 41 1 40,mark 43 1 22,
   mark 47 1 40,mark 49 1 30,mark 51 1 6,pin 225 5 124]
private def layer21to21 : List Row :=
  [mark 24 3 7,mark 25 3 16,mark 26 3 12,mark 27 2 14,
   mark 27 3 11,mark 28 2 8,mark 29 2 28,mark 30 2 9,
   mark 31 2 25,mark 32 2 16,mark 33 2 22,mark 34 2 12,
   mark 35 1 11,mark 35 2 24,mark 36 1 18,mark 38 1 16,
   mark 40 1 1,mark 42 1 20,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 48 1 20,mark 50 1 24]
private theorem part21to21 : Slice ChainPanel.latest 21 21 16 764 774 :=
  slices ChainPanel.latest (h:=970) (ρ:=62) rows21to21 layer21to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
    20 16 [281,481,672,765] [10,14,16,17,18,21] [764,765,766,767,768,769,770,771,772,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 768 [764,765,766,767,768] [769,770,771,772,774] (by exact splitCrowded 765 [764,765] [766,767,768] (by apply splitCrowded 764 [764] [765] <;> decide +kernel) (by exact splitCrowded 766 [766] [767,768] (by decide +kernel) (by apply splitCrowded 767 [767] [768] <;> decide +kernel))) (by exact splitCrowded 770 [769,770] [771,772,774] (by apply splitCrowded 769 [769] [770] <;> decide +kernel) (by exact splitCrowded 771 [771] [772,774] (by decide +kernel) (by apply splitCrowded 772 [772] [774] <;> decide +kernel))))

private def rows21to22 : List Row :=
  [mark 21 5 6,mark 23 4 3,mark 26 3 10,mark 27 3 14,
   mark 32 2 9,mark 34 2 13,pin 225 5 93]
private def layer21to22 : List Row :=
  [mark 21 4 10,mark 22 4 9,mark 23 3 15,mark 23 4 3,
   mark 24 3 9,mark 25 3 19,mark 26 3 2,mark 27 2 4,
   mark 28 2 10,mark 29 2 33,mark 30 1 4,mark 31 2 30,
   mark 32 2 7,mark 33 1 3,mark 33 2 19,mark 35 1 34,
   mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 38]
private theorem part21to22 : Slice ChainPanel.latest 21 22 20 764 774 :=
  slices ChainPanel.latest (h:=866) (ρ:=71) rows21to22 layer21to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    21 20 [82] [16,20,21] [767,771,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band21 : FiniteCuts19227.Band 21 21 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part21to21 part21to22

end JSP233.BalanceWindow

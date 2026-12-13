module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20to20 : List Row :=
  [mark 19 4 9,mark 19 5 1,mark 20 4 10,mark 21 4 19,
   mark 22 3 2,mark 22 4 7,mark 23 3 18,mark 24 3 11,
   mark 25 3 17,mark 26 3 12,mark 27 3 20,mark 30 2 2,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 1 6,mark 35 2 26,mark 36 1 12,mark 36 2 6,
   mark 37 1 22,mark 40 1 12,mark 43 1 22,mark 45 1 44,
   mark 49 1 30,mark 51 1 50,mark 53 1 6,pin 225 5 151]
private def layer20to20 : List Row :=
  [mark 28 2 10,mark 29 2 31,mark 30 1 1,mark 35 2 3,
   mark 38 1 16,mark 39 1 38,mark 41 1 40,mark 42 1 20,
   mark 44 1 22,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 1,mark 50 1 24,mark 52 1 18]
private theorem part20to20 : Slice ChainPanel.latest 20 20 15 764 774 :=
  slices ChainPanel.latest (h:=1056) (ρ:=53) rows20to20 layer20to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
    18 15 [265,440,737,840] [10,13,15,16,17,18,19,20] [764,765,766,767,768,769,770,771,772,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] (by decide +kernel) (by apply splitCells 43 [32,33,34,35,36,37,38,39,40,41,42] [43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 768 [764,765,766,767,768] [769,770,771,772,774] (by exact splitCrowded 765 [764,765] [766,767,768] (by apply splitCrowded 764 [764] [765] <;> decide +kernel) (by exact splitCrowded 766 [766] [767,768] (by decide +kernel) (by apply splitCrowded 767 [767] [768] <;> decide +kernel))) (by exact splitCrowded 770 [769,770] [771,772,774] (by apply splitCrowded 769 [769] [770] <;> decide +kernel) (by exact splitCrowded 771 [771] [772,774] (by decide +kernel) (by apply splitCrowded 772 [772] [774] <;> decide +kernel))))

private def rows20to21 : List Row :=
  [mark 20 5 3,mark 22 4 4,mark 23 3 6,mark 23 4 6,
   mark 34 2 11,mark 35 2 22,pin 225 5 123]
private def layer20to21 : List Row :=
  [mark 20 4 6,mark 21 4 20,mark 22 4 4,mark 23 3 7,
   mark 24 3 12,mark 25 3 16,mark 26 3 12,mark 27 2 15,
   mark 27 3 10,mark 28 2 8,mark 29 2 28,mark 30 2 9,
   mark 31 2 25,mark 32 2 16,mark 33 2 22,mark 34 2 1,
   mark 35 1 13,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 48 1 20,mark 49 1 30,mark 50 1 24,
   mark 51 1 1]
private theorem part20to21 : Slice ChainPanel.latest 20 21 19 764 774 :=
  slices ChainPanel.latest (h:=964) (ρ:=62) rows20to21 layer20to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
    20 19 [72] [15,18,19,20] [766,769,772,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 769 [766,769] [772,774] <;> decide +kernel)

theorem band20 : FiniteCuts19227.Band 20 20 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.BalanceWindow

module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows24to24 : List Row :=
  [mark 23 4 9,mark 23 5 9,mark 24 3 1,mark 24 4 11,
   mark 25 3 16,mark 26 3 12,mark 27 3 26,mark 28 2 3,
   mark 28 3 4,mark 29 2 28,mark 30 2 11,mark 31 2 23,
   mark 32 2 16,mark 33 2 22,mark 34 2 12,mark 35 1 32,
   mark 35 2 3,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 38,pin 225 5 51]
private def layer24to24 : List Row :=
  []
private theorem part24to24 : Slice ChainPanel.latest 24 24 19 764 774 :=
  slices ChainPanel.latest (h:=778) (ρ:=85) rows24to24 layer24to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    23 19 [373,511,580,610] [13,24] [768,773,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows24to25 : List Row :=
  [mark 24 5 1,mark 24 6 4,mark 25 4 14,mark 26 4 7,
   mark 27 3 9,mark 28 3 8,mark 29 3 8,mark 32 2 7,
   mark 33 2 22,mark 34 2 12,mark 35 2 4,pin 225 5 21]
private def layer24to25 : List Row :=
  [mark 24 4 6,mark 25 4 2,mark 26 3 6,mark 27 3 17,
   mark 29 2 20,mark 30 2 16,mark 31 2 18,mark 32 2 9,
   mark 35 1 30,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 11]
private theorem part24to25 : Slice ChainPanel.latest 24 25 23 764 774 :=
  slices ChainPanel.latest (h:=704) (ρ:=90) rows24to25 layer24to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44]
    24 23 [108] [24] [774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band24 : FiniteCuts19227.Band 24 24 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part24to24 part24to25

end JSP233.BalanceWindow

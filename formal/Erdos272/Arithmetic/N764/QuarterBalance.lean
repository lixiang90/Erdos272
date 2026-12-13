module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25to25 : List Row :=
  [mark 24 4 7,mark 24 5 1,mark 24 6 4,mark 25 4 16,
   mark 26 3 5,mark 26 4 7,mark 27 3 26,mark 28 3 8,
   mark 29 2 17,mark 29 3 11,mark 30 2 16,mark 31 2 18,
   mark 32 2 16,mark 33 2 22,mark 34 2 12,mark 35 1 22,
   mark 35 2 12,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 10,pin 225 5 27]
private def layer25to25 : List Row :=
  []
private theorem part25to25 : Slice ChainPanel.latest 25 25 20 764 774 :=
  slices ChainPanel.latest (h:=731) (ρ:=90) rows25to25 layer25to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    24 20 [350,471,541,581] [17,25] [768,773,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows25to26 : List Row :=
  [mark 25 5 13,mark 27 4 13,mark 29 3 16,mark 30 3 7,
   mark 35 2 22,pin 225 5 22]
private def layer25to26 : List Row :=
  [mark 25 4 2,mark 26 4 12,mark 27 3 12,mark 27 4 1,
   mark 28 3 8,mark 29 3 13,mark 31 2 27,mark 32 2 16,
   mark 33 2 22,mark 34 2 12,mark 35 1 6,mark 35 2 6,
   mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 12]
private theorem part25to26 : Slice ChainPanel.latest 25 26 24 764 774 :=
  slices ChainPanel.latest (h:=780) (ρ:=82) rows25to26 layer25to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    25 24 [96] [25] [774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 31 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band25 : FiniteCuts19227.Band 25 25 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part25to25 part25to26

end JSP233.BalanceWindow

module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows27to27 : List Row :=
  [mark 25 5 1,mark 26 4 1,mark 26 5 12,mark 27 4 26,
   mark 28 4 8,mark 29 3 27,mark 30 3 16,mark 31 2 14,
   mark 31 3 5,mark 32 2 16,mark 33 2 22,mark 34 2 12,
   mark 35 2 34,mark 36 2 13,mark 37 2 27,mark 38 1 11,
   mark 38 2 5,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 20,mark 49 1 30,
   mark 50 1 24,mark 51 1 50,mark 52 1 18,mark 53 1 2,
   pin 225 5 31]
private def layer27to27 : List Row :=
  []
private theorem part27to27 : Slice ChainPanel.latest 27 27 22 764 774 :=
  slices ChainPanel.latest (h:=879) (ρ:=0) rows27to27 layer27to27 [16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
    26 22 [423,578,644,687] [27] [768,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 35 [16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows27to28 : List Row :=
  [mark 27 5 5,mark 31 3 2,mark 32 3 16,mark 39 2 13,
   mark 53 1 28,mark 54 1 24,mark 55 1 9,pin 225 5 26]
private def layer27to28 : List Row :=
  [mark 26 5 2,mark 26 6 4,mark 27 4 7,mark 27 5 11,
   mark 28 4 10,mark 29 3 17,mark 29 4 13,mark 30 3 4,
   mark 31 3 28,mark 33 2 19,mark 34 2 15,mark 35 1 2,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 1 23,mark 39 2 3,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 20,mark 49 1 30,
   mark 50 1 24,mark 51 1 50,mark 52 1 18,mark 53 1 10]
private theorem part27to28 : Slice ChainPanel.latest 27 28 26 764 774 :=
  slices ChainPanel.latest (h:=943) (ρ:=0) rows27to28 layer27to28 [17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    27 26 [68] [27] [774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 37 [17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36] [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band27 : FiniteCuts19227.Band 27 27 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part27to27 part27to28

end JSP233.BalanceWindow

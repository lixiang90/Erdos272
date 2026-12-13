module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23to23 : List Row :=
  [mark 22 4 8,mark 23 4 18,mark 24 3 3,mark 24 4 9,
   mark 25 3 16,mark 26 3 12,mark 27 3 19,mark 29 2 11,
   mark 30 2 14,mark 31 2 20,mark 32 2 16,mark 33 2 22,
   mark 34 2 12,mark 35 1 22,mark 35 2 3,mark 36 1 18,
   mark 37 1 22,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 10,pin 225 5 74]
private def layer23to23 : List Row :=
  [mark 27 2 7,mark 28 2 8,mark 29 2 17,mark 35 1 9]
private theorem part23to23 : Slice ChainPanel.latest 23 23 18 764 774 :=
  slices ChainPanel.latest (h:=820) (ρ:=72) rows23to23 layer23to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    22 18 [394,511,603,646] [11,16,19,23] [768,772,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 768 [768] [772,774] <;> decide +kernel)

private def rows23to24 : List Row :=
  [mark 23 5 9,mark 24 4 5,mark 26 3 4,mark 27 3 21,
   mark 31 2 3,mark 32 2 16,mark 33 2 17,pin 225 5 38]
private def layer23to24 : List Row :=
  [mark 23 4 8,mark 24 3 4,mark 24 4 4,mark 25 3 16,
   mark 26 3 8,mark 27 2 4,mark 28 2 8,mark 29 2 28,
   mark 30 2 11,mark 31 2 21,mark 33 1 5,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 8]
private theorem part23to24 : Slice ChainPanel.latest 23 24 22 764 774 :=
  slices ChainPanel.latest (h:=713) (ρ:=85) rows23to24 layer23to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44]
    23 22 [93] [23] [770,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band23 : FiniteCuts19227.Band 23 23 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part23to23 part23to24

end JSP233.BalanceWindow

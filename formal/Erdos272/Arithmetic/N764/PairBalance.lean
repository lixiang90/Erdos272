module

public import Erdos272.Certificates.N764.BalanceBands

@[expose] public section
namespace JSP233.BalanceWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22to22 : List Row :=
  [mark 21 4 11,mark 21 5 5,mark 22 4 9,mark 23 4 7,
   mark 25 3 3,mark 26 3 12,mark 27 3 18,mark 34 2 14,
   mark 35 2 6,mark 39 1 1,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 20,mark 49 1 1,
   pin 225 5 99]
private def layer22to22 : List Row :=
  [mark 23 3 14,mark 24 3 9,mark 25 3 16,mark 28 2 10,
   mark 29 2 33,mark 30 1 3,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 2,mark 35 1 28,mark 36 1 18,
   mark 37 1 22,mark 38 1 16,mark 39 1 38]
private theorem part22to22 : Slice ChainPanel.latest 22 22 17 764 774 :=
  slices ChainPanel.latest (h:=895) (ρ:=71) rows22to22 layer22to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]
    21 17 [319,474,625,707] [11,14,16,17,18,19,22] [765,768,771,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 31 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 768 [765,768] [771,774] (by apply splitCrowded 765 [765] [768] <;> decide +kernel) (by apply splitCrowded 771 [771] [774] <;> decide +kernel))

private def rows22to23 : List Row :=
  [mark 22 6 3,mark 23 4 9,mark 24 4 11,mark 27 3 12,
   mark 32 2 10,mark 33 2 22,mark 34 2 8,pin 225 5 63]
private def layer22to23 : List Row :=
  [mark 22 4 5,mark 23 4 9,mark 25 3 16,mark 26 3 12,
   mark 27 2 9,mark 27 3 6,mark 28 2 8,mark 29 2 28,
   mark 30 2 14,mark 31 2 20,mark 32 2 6,mark 34 1 4,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44]
private theorem part22to23 : Slice ChainPanel.latest 22 23 21 764 774 :=
  slices ChainPanel.latest (h:=783) (ρ:=72) rows22to23 layer22to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    22 21 [93] [18,22] [768,774]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band22 : FiniteCuts19227.Band 22 22 764 774 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.BalanceWindow

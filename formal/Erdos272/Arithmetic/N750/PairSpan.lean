module

public import Erdos272.Certificates.N750.SpanBands

@[expose] public section
namespace JSP233.SpanWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22to22 : List Row :=
  [mark 21 4 11,mark 21 5 6,mark 22 4 9,mark 23 4 3,
   mark 24 3 9,mark 25 3 19,mark 26 3 12,mark 27 3 10,
   mark 31 2 9,mark 32 2 16,mark 33 2 19,mark 34 2 2,
   mark 37 1 12,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 11,pin 225 5 86]
private def layer22to22 : List Row :=
  [mark 23 3 17,mark 27 2 8,mark 28 2 10,mark 29 2 33,
   mark 30 1 4,mark 31 2 22,mark 33 1 3,mark 34 1 10,
   mark 35 1 34,mark 36 1 18,mark 37 1 10]
private theorem part22to22 : Slice ChainPanel.latest 22 22 17 750 763 :=
  slices ChainPanel.latest (h:=832) (ρ:=71) rows22to22 layer22to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    21 17 [334,469,600,656] [10,14,17,19,22] [752,755,758,761,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 755 [752,755] [758,761,763] (by decide +kernel) (by apply splitCrowded 758 [758] [761,763] <;> decide +kernel))

private def rows22to23 : List Row :=
  [mark 22 6 4,mark 23 4 11,mark 24 4 9,mark 27 3 12,
   mark 31 2 7,mark 32 2 16,mark 33 2 17,pin 225 5 54]
private def layer22to23 : List Row :=
  [mark 22 4 4,mark 23 4 7,mark 24 3 3,mark 25 3 16,
   mark 26 3 12,mark 27 2 14,mark 28 2 8,mark 29 2 28,
   mark 30 2 14,mark 31 2 13,mark 33 1 5,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 9]
private theorem part22to23 : Slice ChainPanel.latest 22 23 21 750 763 :=
  slices ChainPanel.latest (h:=739) (ρ:=72) rows22to23 layer22to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    22 21 [92] [19,22] [754,759,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band22 : FiniteCuts19227.Band 22 22 750 763 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.SpanWindow

module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows24to24 : List Row :=
  [mark 23 4 14,mark 23 5 9,mark 24 4 6,mark 25 3 19,
   mark 25 4 1,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 2 31,mark 29 3 2,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 1 17,mark 35 2 11,
   mark 36 1 6,mark 37 1 36,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 25,
   pin 225 5 55]
private def layer24to24 : List Row :=
  []
private theorem part24to24 : Slice ChainPanel.latest 24 24 19 775 799 :=
  slices ChainPanel.latest (h:=800) (ρ:=100) rows24to24 layer24to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    23 19 [400,533,600,640] [13,24] [779,784,789,794,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows24to25 : List Row :=
  [mark 24 6 4,mark 25 4 14,mark 25 5 1,mark 26 4 11,
   mark 27 3 2,mark 28 3 10,mark 29 3 18,mark 32 2 6,
   mark 33 2 19,mark 34 2 15,mark 35 2 13,pin 225 5 21]
private def layer24to25 : List Row :=
  [mark 25 4 4,mark 26 3 1,mark 27 3 17,mark 29 2 14,
   mark 31 2 30,mark 32 2 11,mark 35 1 15,mark 36 1 6,
   mark 37 1 36,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 7]
private theorem part24to25 : Slice ChainPanel.latest 24 25 23 775 799 :=
  slices ChainPanel.latest (h:=704) (ρ:=98) rows24to25 layer24to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    24 23 [124] [24] [791,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band24 : FiniteCuts19227.Band 24 24 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part24to24 part24to25

end JSP233.OffsetWindow

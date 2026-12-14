module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows24to24 : List Row :=
  [mark 23 4 8,mark 23 5 9,mark 24 3 5,mark 24 4 8,
   mark 25 3 16,mark 26 3 12,mark 27 2 4,mark 27 3 21,
   mark 28 2 8,mark 29 2 28,mark 30 2 11,mark 31 2 23,
   mark 32 2 16,mark 33 1 6,mark 33 2 17,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 7,pin 225 5 38]
private def layer24to24 : List Row :=
  []
private theorem part24to24 : Slice ChainPanel.latest 24 24 19 736 749 :=
  slices ChainPanel.latest (h:=712) (ρ:=85) rows24to24 layer24to24 [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44]
    23 19 [340,467,531,557] [12,24] [740,746,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows24to25 : List Row :=
  [mark 23 6 4,mark 25 4 15,mark 26 4 3,mark 27 3 9,
   mark 28 3 8,mark 29 3 4,mark 32 2 5,mark 33 2 22,
   mark 34 2 12,pin 225 5 21]
private def layer24to25 : List Row :=
  [mark 24 4 10,mark 24 5 1,mark 25 4 1,mark 26 3 10,
   mark 27 3 17,mark 29 2 23,mark 30 2 16,mark 31 2 18,
   mark 32 2 12,mark 35 1 34,mark 36 1 18,mark 37 1 22,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 19]
private theorem part24to25 : Slice ChainPanel.latest 24 25 23 736 749 :=
  slices ChainPanel.latest (h:=703) (ρ:=81) rows24to25 layer24to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44]
    24 23 [95] [24] [749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band24 : FiniteCuts19227.Band 24 24 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part24to24 part24to25

end JSP233.TwoMarksWindow

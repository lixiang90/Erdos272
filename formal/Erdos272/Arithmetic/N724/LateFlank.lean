module

public import Erdos272.Certificates.N724.FlankBands

@[expose] public section
namespace JSP233.FlankWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23to23 : List Row :=
  [mark 22 4 7,mark 23 4 18,mark 24 3 6,mark 24 4 6,
   mark 25 3 16,mark 26 3 12,mark 27 2 18,mark 27 3 9,
   mark 28 2 8,mark 29 2 28,mark 30 2 14,mark 31 2 20,
   mark 32 2 16,mark 33 1 8,mark 33 2 14,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 9,pin 225 5 59]
private def layer23to23 : List Row :=
  []
private theorem part23to23 : Slice FlankPanel.latest 23 23 18 724 735 :=
  slices FlankPanel.latest (h:=744) (ρ:=72) rows23to23 layer23to23 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    22 18 [365,493,546,585] [10,15,19,23] [728,734,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 728 [728] [734,735] <;> decide +kernel)

private def rows23to24 : List Row :=
  [mark 23 5 9,mark 24 4 1,mark 27 3 20,mark 32 2 15,
   mark 33 2 13,pin 225 5 35]
private def layer23to24 : List Row :=
  [mark 23 4 8,mark 24 3 5,mark 24 4 7,mark 25 3 16,
   mark 26 3 12,mark 27 2 5,mark 28 2 8,mark 29 2 28,
   mark 30 2 11,mark 31 2 23,mark 32 2 2,mark 33 1 9,
   mark 34 1 12,mark 35 1 34,mark 36 1 18,mark 37 1 22,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 15]
private theorem part23to24 : Slice FlankPanel.latest 23 24 22 724 735 :=
  slices FlankPanel.latest (h:=700) (ρ:=68) rows23to24 layer23to24 [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44]
    23 22 [80] [23] [732,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band23 : FiniteCuts19227.Band 23 23 724 735 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part23to23 part23to24

end JSP233.FlankWindow

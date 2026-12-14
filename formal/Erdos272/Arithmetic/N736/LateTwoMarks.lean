module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23to23 : List Row :=
  [mark 22 4 8,mark 23 4 18,mark 24 3 5,mark 24 4 6,
   mark 25 3 16,mark 26 3 12,mark 27 2 16,mark 27 3 11,
   mark 28 2 8,mark 29 2 28,mark 30 2 14,mark 31 2 20,
   mark 32 2 16,mark 33 1 3,mark 33 2 19,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 21,pin 225 5 62]
private def layer23to23 : List Row :=
  []
private theorem part23to23 : Slice ChainPanel.latest 23 23 18 736 749 :=
  slices ChainPanel.latest (h:=759) (ρ:=72) rows23to23 layer23to23 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    22 18 [372,503,557,597] [11,16,19,23] [739,744,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 739 [739] [744,749] <;> decide +kernel)

private def rows23to24 : List Row :=
  [mark 23 5 9,mark 24 4 5,mark 26 3 5,mark 27 3 20,
   mark 31 2 7,mark 32 2 16,mark 33 2 13,pin 225 5 35]
private def layer23to24 : List Row :=
  [mark 23 4 8,mark 24 3 5,mark 24 4 3,mark 25 3 16,
   mark 26 3 7,mark 27 2 5,mark 28 2 8,mark 29 2 28,
   mark 30 2 11,mark 31 2 17,mark 33 1 9,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 20]
private theorem part23to24 : Slice ChainPanel.latest 23 24 22 736 749 :=
  slices ChainPanel.latest (h:=700) (ρ:=85) rows23to24 layer23to24 [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]
    23 22 [96] [23] [744,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [14,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band23 : FiniteCuts19227.Band 23 23 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part23to23 part23to24

end JSP233.TwoMarksWindow

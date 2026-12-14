module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21to21 : List Row :=
  [mark 20 5 11,mark 21 4 20,mark 22 4 8,mark 23 4 10,
   mark 26 3 6,mark 27 3 10,mark 34 2 7,mark 35 2 14,
   mark 41 1 28,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 23,pin 225 5 105]
private def layer21to21 : List Row :=
  [mark 23 3 7,mark 24 3 12,mark 25 3 16,mark 26 3 7,
   mark 27 2 16,mark 28 2 8,mark 29 2 28,mark 30 2 8,
   mark 31 2 26,mark 32 2 16,mark 33 2 22,mark 34 2 5,
   mark 35 1 19,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 13]
private theorem part21to21 : Slice ChainPanel.latest 21 21 16 736 749 :=
  slices ChainPanel.latest (h:=915) (ρ:=63) rows21to21 layer21to21 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]
    20 16 [307,474,635,721] [10,13,14,16,17,18,21] [736,737,738,739,740,741,742,743,744,745,747,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 741 [736,737,738,739,740,741] [742,743,744,745,747,749] (by exact splitCrowded 738 [736,737,738] [739,740,741] (by exact splitCrowded 736 [736] [737,738] (by decide +kernel) (by apply splitCrowded 737 [737] [738] <;> decide +kernel)) (by exact splitCrowded 739 [739] [740,741] (by decide +kernel) (by apply splitCrowded 740 [740] [741] <;> decide +kernel))) (by exact splitCrowded 744 [742,743,744] [745,747,749] (by exact splitCrowded 742 [742] [743,744] (by decide +kernel) (by apply splitCrowded 743 [743] [744] <;> decide +kernel)) (by exact splitCrowded 745 [745] [747,749] (by decide +kernel) (by apply splitCrowded 747 [747] [749] <;> decide +kernel))))

private def rows21to22 : List Row :=
  [mark 21 5 6,mark 22 4 2,mark 23 4 1,mark 25 3 10,
   mark 26 3 12,mark 27 3 2,mark 31 2 1,mark 32 2 16,
   mark 33 2 5,pin 225 5 75]
private def layer21to22 : List Row :=
  [mark 21 4 11,mark 22 4 7,mark 23 3 19,mark 24 3 9,
   mark 25 3 9,mark 27 2 17,mark 28 2 10,mark 29 2 33,
   mark 30 1 3,mark 31 2 29,mark 33 1 18,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 27]
private theorem part21to22 : Slice ChainPanel.latest 21 22 20 736 749 :=
  slices ChainPanel.latest (h:=777) (ρ:=71) rows21to22 layer21to22 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    21 20 [81] [16,21] [739,743,748,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band21 : FiniteCuts19227.Band 21 21 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part21to21 part21to22

end JSP233.TwoMarksWindow

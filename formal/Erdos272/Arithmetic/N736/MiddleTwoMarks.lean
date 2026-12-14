module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20to20 : List Row :=
  [mark 19 4 7,mark 19 5 3,mark 20 4 10,mark 21 4 19,
   mark 22 4 9,mark 23 3 15,mark 23 4 2,mark 24 3 5,
   mark 25 3 17,mark 26 3 12,mark 27 3 19,mark 29 2 28,
   mark 31 2 30,mark 39 1 38,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 47 1 40,mark 50 1 24,mark 51 1 4,
   pin 225 5 133]
private def layer20to20 : List Row :=
  [mark 24 3 7,mark 27 2 1,mark 28 2 10,mark 29 2 4,
   mark 30 1 2,mark 30 2 2,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 1 10,mark 35 2 24,mark 36 1 18,
   mark 37 1 22,mark 38 1 16,mark 40 1 12,mark 41 1 40,
   mark 45 1 44,mark 46 1 16,mark 48 1 20,mark 49 1 30,
   mark 51 1 31]
private theorem part20to20 : Slice ChainPanel.latest 20 20 15 736 749 :=
  slices ChainPanel.latest (h:=999) (ρ:=53) rows20to20 layer20to20 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
    18 15 [231,384,640,792] [9,12,13,15,16,17,18,19,20] [736,737,738,739,740,741,742,744,745,747,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] (by decide +kernel) (by apply splitCells 41 [31,32,33,34,35,36,37,38,39,40] [41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 740 [736,737,738,739,740] [741,742,744,745,747,749] (by exact splitCrowded 737 [736,737] [738,739,740] (by apply splitCrowded 736 [736] [737] <;> decide +kernel) (by exact splitCrowded 738 [738] [739,740] (by decide +kernel) (by apply splitCrowded 739 [739] [740] <;> decide +kernel))) (by exact splitCrowded 744 [741,742,744] [745,747,749] (by exact splitCrowded 741 [741] [742,744] (by decide +kernel) (by apply splitCrowded 742 [742] [744] <;> decide +kernel)) (by exact splitCrowded 745 [745] [747,749] (by decide +kernel) (by apply splitCrowded 747 [747] [749] <;> decide +kernel))))

private def rows20to21 : List Row :=
  [mark 20 5 11,mark 22 4 1,mark 23 4 9,mark 27 3 6,
   mark 33 2 16,mark 34 2 12,mark 35 2 5,pin 225 5 100]
private def layer20to21 : List Row :=
  [mark 21 4 19,mark 22 4 7,mark 23 3 9,mark 24 3 12,
   mark 25 3 16,mark 26 3 12,mark 27 2 20,mark 27 3 1,
   mark 28 2 8,mark 29 2 28,mark 30 2 8,mark 31 2 26,
   mark 32 2 16,mark 33 2 6,mark 35 1 29,mark 36 1 18,
   mark 37 1 22,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20]
private theorem part20to21 : Slice ChainPanel.latest 20 21 19 736 749 :=
  slices ChainPanel.latest (h:=887) (ρ:=63) rows20to21 layer20to21 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48]
    20 19 [72] [14,18,19,20] [739,744,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 739 [739] [744,749] <;> decide +kernel)

theorem band20 : FiniteCuts19227.Band 20 20 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.TwoMarksWindow

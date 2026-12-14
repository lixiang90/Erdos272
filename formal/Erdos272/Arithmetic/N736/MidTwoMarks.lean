module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19to19 : List Row :=
  [mark 18 4 13,mark 19 4 10,mark 20 4 10,mark 21 3 3,
   mark 21 4 16,mark 22 3 8,mark 23 3 18,mark 24 3 12,
   mark 25 3 16,mark 26 3 12,mark 27 3 17,mark 29 2 28,
   mark 30 2 7,mark 31 2 22,mark 32 2 16,mark 34 2 12,
   mark 35 1 2,mark 35 2 31,mark 36 1 12,mark 36 2 6,
   mark 37 2 7,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 46 1 16,
   mark 50 1 24,mark 51 1 16,pin 225 5 160]
private def layer19to19 : List Row :=
  [mark 27 2 9,mark 28 2 8,mark 31 2 5,mark 33 2 22,
   mark 37 1 16,mark 44 1 22,mark 45 1 44,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 51 1 35,mark 52 1 18,
   mark 53 1 31]
private theorem part19to19 : Slice ChainPanel.latest 19 19 14 736 749 :=
  slices ChainPanel.latest (h:=1086) (ρ:=49) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
    17 14 [278,458,769,870] [10,13,14,15,16,17,18,19] [736,737,738,739,740,741,742,744,745,747,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] (by decide +kernel) (by apply splitCells 42 [31,32,33,34,35,36,37,38,39,40,41] [42,43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 740 [736,737,738,739,740] [741,742,744,745,747,749] (by exact splitCrowded 737 [736,737] [738,739,740] (by apply splitCrowded 736 [736] [737] <;> decide +kernel) (by exact splitCrowded 738 [738] [739,740] (by decide +kernel) (by apply splitCrowded 739 [739] [740] <;> decide +kernel))) (by exact splitCrowded 744 [741,742,744] [745,747,749] (by exact splitCrowded 741 [741] [742,744] (by decide +kernel) (by apply splitCrowded 742 [742] [744] <;> decide +kernel)) (by exact splitCrowded 745 [745] [747,749] (by decide +kernel) (by apply splitCrowded 747 [747] [749] <;> decide +kernel))))

private def rows19to20 : List Row :=
  [mark 19 4 5,mark 19 5 5,mark 20 4 6,mark 23 3 13,
   mark 29 2 13,pin 225 5 129]
private def layer19to20 : List Row :=
  [mark 20 4 4,mark 21 4 19,mark 22 4 9,mark 23 3 2,
   mark 23 4 3,mark 24 3 11,mark 25 3 17,mark 26 3 12,
   mark 27 2 1,mark 27 3 19,mark 28 2 10,mark 29 2 19,
   mark 30 1 2,mark 30 2 2,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 1 13,mark 35 2 21,
   mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 51 1 26]
private theorem part19to20 : Slice ChainPanel.latest 19 20 18 736 749 :=
  slices ChainPanel.latest (h:=986) (ρ:=53) rows19to20 layer19to20 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
    19 18 [62] [14,17,18,19] [737,739,741,744,747,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] (by decide +kernel) (by apply splitCells 41 [31,32,33,34,35,36,37,38,39,40] [41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 741 [737,739,741] [744,747,749] (by apply splitCrowded 737 [737] [739,741] <;> decide +kernel) (by apply splitCrowded 744 [744] [747,749] <;> decide +kernel))

theorem band19 : FiniteCuts19227.Band 19 19 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.TwoMarksWindow

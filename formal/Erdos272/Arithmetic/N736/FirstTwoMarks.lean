module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18to18 : List Row :=
  [mark 17 4 17,mark 18 4 8,mark 19 4 10,mark 20 4 10,
   mark 21 3 17,mark 21 4 3,mark 22 3 8,mark 23 3 18,
   mark 24 3 12,mark 25 3 16,mark 26 3 12,mark 27 2 10,
   mark 27 3 11,mark 31 2 15,mark 35 1 6,mark 38 1 16,
   mark 40 1 12,mark 41 1 40,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 48 1 20,mark 51 1 50,mark 54 1 24,
   mark 55 1 2,pin 225 5 188]
private def layer18to18 : List Row :=
  [mark 28 2 10,mark 29 2 30,mark 30 2 3,mark 31 2 16,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 1 12,mark 36 2 6,mark 37 2 22,mark 39 1 38,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 49 1 30,
   mark 50 1 24,mark 52 1 18,mark 53 1 38,mark 55 1 33]
private theorem part18to18 : Slice ChainPanel.latest 18 18 13 736 749 :=
  slices ChainPanel.latest (h:=1174) (ρ:=44) rows18to18 layer18to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    17 13 [319,615,882,936] [10,13,14,15,16,17,18] [736,737,738,739,740,741,742,744,746,748,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 43 [31,32,33,34,35,36,37,38,39,40,41,42] [43,44,45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 740 [736,737,738,739,740] [741,742,744,746,748,749] (by exact splitCrowded 737 [736,737] [738,739,740] (by apply splitCrowded 736 [736] [737] <;> decide +kernel) (by exact splitCrowded 738 [738] [739,740] (by decide +kernel) (by apply splitCrowded 739 [739] [740] <;> decide +kernel))) (by exact splitCrowded 744 [741,742,744] [746,748,749] (by exact splitCrowded 741 [741] [742,744] (by decide +kernel) (by apply splitCrowded 742 [742] [744] <;> decide +kernel)) (by exact splitCrowded 746 [746] [748,749] (by decide +kernel) (by apply splitCrowded 748 [748] [749] <;> decide +kernel))))

private def rows18to19 : List Row :=
  [mark 21 4 10,mark 27 3 15,mark 30 2 7,mark 35 2 9,
   mark 36 2 6,pin 225 5 162]
private def layer18to19 : List Row :=
  [mark 18 4 13,mark 19 4 10,mark 20 4 10,mark 21 3 3,
   mark 21 4 7,mark 22 3 8,mark 23 3 18,mark 24 3 12,
   mark 25 3 16,mark 26 3 12,mark 27 2 8,mark 27 3 3,
   mark 28 2 8,mark 29 2 28,mark 31 2 27,mark 32 2 16,
   mark 33 2 22,mark 34 2 12,mark 35 1 3,mark 35 2 22,
   mark 36 1 12,mark 37 1 12,mark 37 2 10,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 48 1 20,mark 49 1 30,mark 50 1 24,
   mark 51 1 50,mark 52 1 18,mark 53 1 38,mark 54 1 3]
private theorem part18to19 : Slice ChainPanel.latest 18 19 17 736 749 :=
  slices ChainPanel.latest (h:=1098) (ρ:=49) rows18to19 layer18to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54]
    18 17 [60] [13,16,17,18] [736,738,740,742,744,746,748,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54] (by decide +kernel) (by apply splitCells 43 [31,32,33,34,35,36,37,38,39,40,41,42] [43,44,45,46,47,48,49,50,51,52,53,54] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 742 [736,738,740,742] [744,746,748,749] (by apply splitCrowded 738 [736,738] [740,742] <;> decide +kernel) (by apply splitCrowded 746 [744,746] [748,749] <;> decide +kernel))

theorem band18 : FiniteCuts19227.Band 18 18 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.TwoMarksWindow

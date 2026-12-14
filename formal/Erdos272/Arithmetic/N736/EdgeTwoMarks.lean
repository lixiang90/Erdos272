module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17to17 : List Row :=
  [mark 16 4 8,mark 17 4 16,mark 18 4 8,mark 19 4 10,
   mark 20 4 10,mark 21 3 14,mark 21 4 5,mark 22 3 9,
   mark 23 3 18,mark 24 3 11,mark 25 3 17,mark 26 3 12,
   mark 27 2 2,mark 27 3 19,mark 34 2 15,mark 35 2 28,
   mark 37 2 34,mark 39 1 32,mark 39 2 7,mark 40 1 12,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 51 1 19,
   mark 52 1 18,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 57 1 56,mark 59 1 26,pin 225 5 231]
private def layer17to17 : List Row :=
  [mark 28 2 10,mark 29 2 31,mark 30 2 2,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 35 1 3,mark 36 2 6,
   mark 37 2 2,mark 38 2 17,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 47 1 40,mark 48 1 20,mark 49 1 30,
   mark 50 1 24,mark 51 1 32,mark 56 1 28,mark 58 1 16]
private theorem part17to17 : Slice ChainPanel.latest 17 17 12 736 749 :=
  slices ChainPanel.latest (h:=1335) (ρ:=36) rows17to17 layer17to17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    16 12 [389,758,997,1060] [10,12,13,14,15,16,17] [736,737,738,739,740,741,742,744,745,746,747,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 45 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 741 [736,737,738,739,740,741] [742,744,745,746,747,749] (by exact splitCrowded 738 [736,737,738] [739,740,741] (by exact splitCrowded 736 [736] [737,738] (by decide +kernel) (by apply splitCrowded 737 [737] [738] <;> decide +kernel)) (by exact splitCrowded 739 [739] [740,741] (by decide +kernel) (by apply splitCrowded 740 [740] [741] <;> decide +kernel))) (by exact splitCrowded 745 [742,744,745] [746,747,749] (by exact splitCrowded 742 [742] [744,745] (by decide +kernel) (by apply splitCrowded 744 [744] [745] <;> decide +kernel)) (by exact splitCrowded 746 [746] [747,749] (by decide +kernel) (by apply splitCrowded 747 [747] [749] <;> decide +kernel))))

private def rows17to18 : List Row :=
  [mark 21 3 13,mark 21 4 2,mark 27 2 1,mark 30 2 3,
   mark 31 2 8,mark 38 2 8,mark 50 1 5,pin 225 5 203]
private def layer17to18 : List Row :=
  [mark 17 4 16,mark 18 4 8,mark 19 4 10,mark 20 4 10,
   mark 21 3 1,mark 21 4 5,mark 22 3 8,mark 23 3 18,
   mark 24 3 12,mark 25 3 16,mark 26 3 12,mark 27 3 20,
   mark 28 2 10,mark 29 2 30,mark 30 1 1,mark 31 2 22,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 1 4,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 1 9,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 48 1 20,mark 49 1 30,mark 50 1 19,
   mark 51 1 50,mark 52 1 18,mark 53 1 38,mark 54 1 24,
   mark 55 1 34,mark 56 1 28,mark 57 1 29]
private theorem part17to18 : Slice ChainPanel.latest 17 18 16 736 749 :=
  slices ChainPanel.latest (h:=1246) (ρ:=44) rows17to18 layer17to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    17 16 [54] [13,15,16,17] [736,737,738,740,742,744,746,748,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 44 [31,32,33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 740 [736,737,738,740] [742,744,746,748,749] (by apply splitCrowded 737 [736,737] [738,740] <;> decide +kernel) (by exact splitCrowded 744 [742,744] [746,748,749] (by decide +kernel) (by apply splitCrowded 746 [746] [748,749] <;> decide +kernel)))

theorem band17 : FiniteCuts19227.Band 17 17 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part17to17 part17to18

end JSP233.TwoMarksWindow

module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16to16 : List Row :=
  [mark 15 4 11,mark 16 4 8,mark 17 3 8,mark 17 4 9,
   mark 18 3 4,mark 19 3 14,mark 20 3 10,mark 21 3 12,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 1 4,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 1 4,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 12,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 45 1 32,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 51 1 50,mark 53 1 38,
   mark 54 1 24,mark 56 1 28,mark 59 1 55,pin 225 5 281]
private def layer16to16 : List Row :=
  [mark 30 1 4,mark 38 1 5,mark 43 1 22,mark 44 1 22,
   mark 45 1 12,mark 46 1 16,mark 50 1 24,mark 52 1 18,
   mark 55 1 34,mark 57 1 56,mark 58 1 16]
private theorem part16to16 : Slice ChainPanel.latest 16 16 11 736 749 :=
  slices ChainPanel.latest (h:=1411) (ρ:=33) rows16to16 layer16to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    15 11 [476,935,1058,1096] [10,12,13,14,15,16] [736,738,740,742,744,746,748,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 45 [31,32,33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 742 [736,738,740,742] [744,746,748,749] (by apply splitCrowded 738 [736,738] [740,742] <;> decide +kernel) (by apply splitCrowded 746 [744,746] [748,749] <;> decide +kernel))

private def rows16to17 : List Row :=
  [mark 16 4 7,mark 17 4 16,mark 18 4 8,mark 19 4 10,
   mark 20 4 10,mark 23 3 18,mark 24 3 7,mark 25 3 16,
   mark 27 2 3,mark 27 3 18,mark 28 2 10,mark 29 2 30,
   mark 30 2 3,mark 31 2 30,mark 33 2 19,mark 36 2 6,
   mark 43 1 22,mark 45 1 44,mark 51 1 50,mark 59 1 48,
   pin 225 5 247]
private def layer16to17 : List Row :=
  [mark 21 3 20,mark 22 3 8,mark 24 3 5,mark 26 3 12,
   mark 27 2 1,mark 30 1 1,mark 32 2 16,mark 34 2 15,
   mark 35 1 3,mark 35 2 28,mark 37 2 36,mark 38 2 17,
   mark 39 1 27,mark 39 2 11,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 44 1 22,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 52 1 18,
   mark 53 1 38,mark 54 1 24,mark 55 1 34,mark 56 1 28,
   mark 57 1 56,mark 58 1 16,mark 59 1 4]
private theorem part16to17 : Slice ChainPanel.latest 16 17 15 736 749 :=
  slices ChainPanel.latest (h:=1376) (ρ:=35) rows16to17 layer16to17 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    16 15 [212] [12,15,16] [736,737,738,739,740,741,742,743,744,745,746,747,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 45 [31,32,33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 741 [736,737,738,739,740,741] [742,743,744,745,746,747,749] (by exact splitCrowded 738 [736,737,738] [739,740,741] (by apply splitCrowded 736 [736] [737,738] <;> decide +kernel) (by apply splitCrowded 739 [739] [740,741] <;> decide +kernel)) (by exact splitCrowded 744 [742,743,744] [745,746,747,749] (by apply splitCrowded 742 [742] [743,744] <;> decide +kernel) (by apply splitCrowded 746 [745,746] [747,749] <;> decide +kernel)))

theorem band16 : FiniteCuts19227.Band 16 16 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part16to16 part16to17

end JSP233.TwoMarksWindow

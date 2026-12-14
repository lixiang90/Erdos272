module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22to22 : List Row :=
  [mark 21 4 11,mark 21 5 5,mark 22 4 9,mark 23 3 13,
   mark 23 4 2,mark 24 3 9,mark 25 3 19,mark 26 3 12,
   mark 27 3 5,mark 29 2 1,mark 31 2 30,mark 32 2 16,
   mark 33 2 12,mark 35 1 6,mark 36 1 18,mark 37 1 22,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 1,pin 225 5 80]
private def layer22to22 : List Row :=
  [mark 23 3 6,mark 27 2 13,mark 28 2 10,mark 29 2 32,
   mark 30 1 3,mark 33 1 11,mark 34 1 12,mark 35 1 29]
private theorem part22to22 : Slice ChainPanel.latest 22 22 17 736 749 :=
  slices ChainPanel.latest (h:=800) (ρ:=71) rows22to22 layer22to22 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46]
    21 17 [342,466,587,631] [10,14,16,17,18,19,22] [738,740,743,746,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 740 [738,740] [743,746,749] (by apply splitCrowded 738 [738] [740] <;> decide +kernel) (by exact splitCrowded 743 [743] [746,749] (by decide +kernel) (by apply splitCrowded 746 [746] [749] <;> decide +kernel)))

private def rows22to23 : List Row :=
  [mark 22 6 3,mark 23 4 12,mark 24 4 8,mark 26 3 4,
   mark 27 3 8,mark 31 2 16,mark 32 2 16,mark 33 2 8,
   pin 225 5 49]
private def layer22to23 : List Row :=
  [mark 22 4 4,mark 23 4 6,mark 24 3 5,mark 25 3 16,
   mark 26 3 8,mark 27 2 18,mark 28 2 8,mark 29 2 28,
   mark 30 2 14,mark 31 2 4,mark 33 1 14,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 9]
private theorem part22to23 : Slice ChainPanel.latest 22 23 21 736 749 :=
  slices ChainPanel.latest (h:=712) (ρ:=72) rows22to23 layer22to23 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44]
    22 21 [92] [19,22] [740,745,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band22 : FiniteCuts19227.Band 22 22 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.TwoMarksWindow

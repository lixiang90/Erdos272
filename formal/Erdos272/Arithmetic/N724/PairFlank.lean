module

public import Erdos272.Certificates.N724.FlankBands

@[expose] public section
namespace JSP233.FlankWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22to22 : List Row :=
  [mark 21 4 11,mark 21 5 6,mark 22 4 9,mark 23 3 18,
   mark 23 4 2,mark 24 3 9,mark 25 3 19,mark 26 3 12,
   mark 27 3 5,mark 29 2 11,mark 31 2 30,mark 32 2 16,
   mark 33 2 11,mark 35 1 16,mark 36 1 18,mark 37 1 22,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 43,
   pin 225 5 79]
private def layer22to22 : List Row :=
  [mark 27 2 13,mark 28 2 10,mark 29 2 23,mark 30 1 3,
   mark 33 1 12,mark 34 1 12,mark 35 1 18]
private theorem part22to22 : Slice FlankPanel.latest 22 22 17 724 735 :=
  slices FlankPanel.latest (h:=797) (ρ:=71) rows22to22 layer22to22 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    21 17 [350,473,590,628] [10,14,15,17,18,19,22] [726,729,732,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 729 [726,729] [732,735] (by apply splitCrowded 726 [726] [729] <;> decide +kernel) (by apply splitCrowded 732 [732] [735] <;> decide +kernel))

private def rows22to23 : List Row :=
  [mark 22 6 3,mark 23 4 13,mark 24 4 7,mark 26 3 5,
   mark 27 3 7,mark 31 2 19,mark 32 2 16,mark 33 2 5,
   pin 225 5 47]
private def layer22to23 : List Row :=
  [mark 22 4 5,mark 23 4 5,mark 24 3 4,mark 25 3 16,
   mark 26 3 7,mark 27 2 20,mark 28 2 8,mark 29 2 28,
   mark 30 2 14,mark 31 2 1,mark 33 1 17,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22]
private theorem part22to23 : Slice FlankPanel.latest 22 23 21 724 735 :=
  slices FlankPanel.latest (h:=701) (ρ:=72) rows22to23 layer22to23 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]
    22 21 [92] [19,22] [728,734,735]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band22 : FiniteCuts19227.Band 22 22 724 735 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.FlankWindow

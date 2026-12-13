module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows12to12 : List Row :=
  [mark 49 1 366,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 67,mark 68 1 24,mark 11 2 11,
   mark 12 2 2,mark 13 2 12,mark 14 2 5,mark 15 2 7,
   mark 16 2 8,mark 17 2 18,mark 18 2 3,mark 19 2 19,
   mark 20 2 6,mark 21 2 11,mark 22 2 9,mark 23 2 25,
   mark 24 2 4,mark 25 2 20,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 18,pin 225 4 653]
private def layer12to12 : List Row :=
  []
private theorem part12to12 : Slice ReachPanel.latest 12 12 7 900 949 :=
  slices ReachPanel.latest (h:=2021) rows12to12 layer12to12 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68]
    11 7 [1010,1347,1351,1357] [12] [912,927,943,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 28 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] [28,29,31,32,33,34,35,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] (by decide +kernel) (by apply splitCells 55 [28,29,31,32,33,34,35,49,50,51,52,53,54] [55,56,57,58,59,61,62,63,64,65,66,67,68] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 927 [912,927] [943,949] <;> decide +kernel)

private def rows12to13 : List Row :=
  [mark 44 1 7,mark 21 2 6,pin 225 4 647]
private def layer12to13 : List Row :=
  [mark 49 1 345,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 67,mark 68 1 30,mark 12 2 2,
   mark 13 2 12,mark 14 2 5,mark 15 2 7,mark 16 2 8,
   mark 17 2 18,mark 18 2 3,mark 19 2 19,mark 20 2 6,
   mark 21 2 5,mark 22 2 9,mark 23 2 25,mark 24 2 4,
   mark 25 2 20,mark 26 2 11,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 4]
private theorem part12to13 : Slice ReachPanel.latest 12 13 11 900 949 :=
  slices ReachPanel.latest (h:=2021) rows12to13 layer12to13 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,44,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68]
    12 11 [18] [12] [910,921,933,946,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,44,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] (by decide +kernel) (by apply splitCells 54 [29,31,32,33,34,35,36,44,49,50,51,52,53] [54,55,56,57,58,59,61,62,63,64,65,66,67,68] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 921 [910,921] [933,946,949] (by decide +kernel) (by apply splitCrowded 933 [933] [946,949] <;> decide +kernel))

theorem band12 : FiniteCuts19227.Band 12 12 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part12to12 part12to13

end JSP233.ReachWindow

module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows24to24 : List Row :=
  [mark 41 1 5,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 40,mark 35 2 12,
   mark 36 2 6,mark 37 2 36,mark 38 2 1,mark 27 3 9,
   mark 28 3 10,mark 29 3 29,mark 23 4 16,mark 24 4 4,
   mark 25 4 11,mark 23 5 9,pin 225 5 95]
private def layer24to24 : List Row :=
  [mark 38 1 16,mark 39 1 26,mark 40 1 12,mark 41 1 44,
   mark 29 2 5,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 17,mark 25 3 9,mark 26 3 11,
   mark 27 3 10]
private theorem part24to24 : Slice ReachPanel.latest 24 24 19 900 949 :=
  slices ReachPanel.latest (h:=1000) rows24to24 layer24to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    23 19 [400,564,720,800] [14,20,24] [902,905,908,912,916,920,924,928,932,936,941,946,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 920 [902,905,908,912,916,920] [924,928,932,936,941,946,949] (by apply splitCrowded 908 [902,905,908] [912,916,920] <;> decide +kernel) (by exact splitCrowded 932 [924,928,932] [936,941,946,949] (by decide +kernel) (by apply splitCrowded 941 [936,941] [946,949] <;> decide +kernel)))

private def rows24to25 : List Row :=
  [mark 50 1 15,mark 53 1 60,mark 37 2 12,mark 38 2 17,
   mark 39 2 10,mark 29 3 1,mark 31 3 20,mark 25 4 18,
   mark 23 6 4,pin 225 5 80]
private def layer24to25 : List Row :=
  [mark 39 1 16,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 51 1 32,
   mark 52 1 22,mark 54 1 9,mark 55 1 42,mark 56 1 13,
   mark 31 2 11,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 25,mark 27 3 10,
   mark 28 3 10,mark 29 3 32,mark 24 4 4,mark 25 4 3,
   mark 26 4 11,mark 27 4 9,mark 23 5 1]
private theorem part24to25 : Slice ReachPanel.latest 24 25 23 900 949 :=
  slices ReachPanel.latest (h:=1000) rows24to25 layer24to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    24 23 [95] [22,24] [903,908,913,919,925,931,937,944,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 46 [36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 919 [903,908,913,919] [925,931,937,944,949] <;> decide +kernel)

theorem band24 : FiniteCuts19227.Band 24 24 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part24to24 part24to25

end JSP233.ReachWindow

module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows14to14 : List Row :=
  [mark 43 1 28,mark 44 1 18,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 54 1 9,mark 55 1 42,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,mark 65 1 54,mark 66 1 5,mark 67 1 67,
   mark 68 1 30,mark 69 1 53,mark 70 1 11,mark 72 1 12,
   mark 27 2 14,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 48,mark 42 2 1,mark 43 2 15,
   mark 12 3 2,mark 13 3 12,mark 14 3 5,mark 15 3 7,
   mark 16 3 8,mark 17 3 18,mark 18 3 3,mark 19 3 19,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 6,
   pin 225 4 475,pin 225 5 3]
private def layer14to14 : List Row :=
  [mark 45 1 21,mark 53 1 60,mark 56 1 20,mark 64 1 32,
   mark 65 1 6,mark 71 1 81,mark 73 1 11]
private theorem part14to14 : Slice ReachPanel.latest 14 14 9 900 949 :=
  slices ReachPanel.latest (h:=2020) rows14to14 layer14to14 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71,72,73]
    13 9 [778,1346,1515,1521] [14] [902,905,909,912,916,920,924,929,936,943,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 28 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] [28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71,72,73] (by decide +kernel) (by exact splitCells 49 [28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71,72,73] (by decide +kernel) (by apply splitCells 62 [49,50,51,52,53,54,55,56,57,58,59,61] [62,63,64,65,66,67,68,69,70,71,72,73] <;> decide +kernel))) (by decide +kernel)
    (by decide) (by exact splitCrowded 916 [902,905,909,912,916] [920,924,929,936,943,949] (by exact splitCrowded 905 [902,905] [909,912,916] (by decide +kernel) (by apply splitCrowded 909 [909] [912,916] <;> decide +kernel)) (by exact splitCrowded 929 [920,924,929] [936,943,949] (by apply splitCrowded 920 [920] [924,929] <;> decide +kernel) (by apply splitCrowded 936 [936] [943,949] <;> decide +kernel)))

private def rows14to15 : List Row :=
  [mark 66 1 5,mark 68 1 28,mark 27 2 15,pin 225 4 457]
private def layer14to15 : List Row :=
  [mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 32,mark 65 1 59,mark 67 1 67,mark 68 1 3,
   mark 69 1 53,mark 70 1 11,mark 71 1 52,mark 26 2 6,
   mark 27 2 5,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 48,mark 42 2 1,mark 13 3 12,
   mark 14 3 5,mark 15 3 7,mark 16 3 8,mark 17 3 18,
   mark 18 3 3,mark 19 3 19,mark 20 3 6,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 5]
private theorem part14to15 : Slice ReachPanel.latest 14 15 13 900 949 :=
  slices ReachPanel.latest (h:=1947) rows14to15 layer14to15 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71]
    14 13 [31] [13,14] [903,908,913,919,925,933,942,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71] (by decide +kernel) (by exact splitCells 50 [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71] (by decide +kernel) (by apply splitCells 60 [50,51,52,53,54,55,56,57,58,59] [61,62,63,64,65,66,67,68,69,70,71] <;> decide +kernel))) (by decide +kernel)
    (by decide) (by exact splitCrowded 919 [903,908,913,919] [925,933,942,949] (by apply splitCrowded 908 [903,908] [913,919] <;> decide +kernel) (by apply splitCrowded 933 [925,933] [942,949] <;> decide +kernel))

theorem band14 : FiniteCuts19227.Band 14 14 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part14to14 part14to15

end JSP233.ReachWindow

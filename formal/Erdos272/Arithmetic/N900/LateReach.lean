module

public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ReachWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23to23 : List Row :=
  [mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 1,
   mark 50 1 15,mark 51 1 32,mark 53 1 60,mark 54 1 9,
   mark 55 1 26,mark 22 4 9,mark 23 4 25,mark 24 4 4,
   mark 25 4 7,mark 22 6 1,pin 225 5 110]
private def layer23to23 : List Row :=
  [mark 37 1 12,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 49 1 45,mark 52 1 22,mark 29 2 22,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 25,mark 25 3 14,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 11]
private theorem part23to23 : Slice ReachPanel.latest 23 23 18 900 949 :=
  slices ReachPanel.latest (h:=1001) rows23to23 layer23to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    22 18 [316,504,684,797] [12,16,18,20,23] [902,905,909,913,917,921,925,930,935,940,945,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 921 [902,905,909,913,917,921] [925,930,935,940,945,949] (by exact splitCrowded 909 [902,905,909] [913,917,921] (by apply splitCrowded 902 [902] [905,909] <;> decide +kernel) (by apply splitCrowded 913 [913] [917,921] <;> decide +kernel)) (by exact splitCrowded 935 [925,930,935] [940,945,949] (by apply splitCrowded 925 [925] [930,935] <;> decide +kernel) (by apply splitCrowded 940 [940] [945,949] <;> decide +kernel)))

private def rows23to24 : List Row :=
  [mark 46 1 21,mark 48 1 8,mark 55 1 38,mark 37 2 24,
   mark 38 2 3,mark 29 3 20,mark 23 5 10,mark 23 7 1,
   pin 225 5 94]
private def layer23to24 : List Row :=
  [mark 38 1 14,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 47 1 53,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 4,
   mark 29 2 3,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 12,
   mark 25 3 7,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 11,mark 23 4 14,mark 24 4 4,mark 25 4 13]
private theorem part23to24 : Slice ReachPanel.latest 23 24 22 900 949 :=
  slices ReachPanel.latest (h:=1001) rows23to24 layer23to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    23 22 [75] [20,23] [902,905,909,912,916,920,924,928,932,936,942,948,949]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 920 [902,905,909,912,916,920] [924,928,932,936,942,948,949] (by apply splitCrowded 909 [902,905,909] [912,916,920] <;> decide +kernel) (by apply splitCrowded 932 [924,928,932] [936,942,948,949] <;> decide +kernel))

theorem band23 : FiniteCuts19227.Band 23 23 900 949 :=
  combine ReachPanel.latest (by decide) (by decide) (by decide) part23to23 part23to24

end JSP233.ReachWindow

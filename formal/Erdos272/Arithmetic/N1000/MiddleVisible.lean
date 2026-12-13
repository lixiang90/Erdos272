module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20to20 : List Row :=
  [mark 41 1 10,mark 42 1 1,mark 43 1 43,mark 45 1 21,
   mark 47 1 53,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 11,mark 61 1 60,mark 63 1 33,mark 32 2 16,
   mark 34 2 15,mark 37 2 16,mark 39 2 26,mark 40 2 12,
   mark 41 2 38,mark 23 3 5,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 33,
   mark 31 3 14,mark 18 4 3,mark 19 4 19,mark 20 4 6,
   mark 21 4 11,mark 22 4 9,mark 23 4 20,mark 18 5 1,
   pin 225 5 237]
private def layer20to20 : List Row :=
  [mark 44 1 18,mark 46 1 21,mark 48 1 8,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 59 1 60,mark 62 1 29,
   mark 64 1 32,mark 65 1 35,mark 31 2 17,mark 33 2 19,
   mark 35 2 28,mark 36 2 6,mark 37 2 20,mark 38 2 17]
private theorem part20to20 : Slice 20 20 15 1000 1049 :=
  slices (h:=1485) rows20to20 layer20to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    19 15 [446,881,1112,1187] [13,16,18,20] [1001,1003,1005,1008,1010,1013,1016,1020,1024,1028,1032,1036,1040,1045,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 49 [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1016 [1001,1003,1005,1008,1010,1013,1016] [1020,1024,1028,1032,1036,1040,1045,1049] (by exact splitCrowded 1005 [1001,1003,1005] [1008,1010,1013,1016] (by apply splitCrowded 1001 [1001] [1003,1005] <;> decide +kernel) (by apply splitCrowded 1010 [1008,1010] [1013,1016] <;> decide +kernel)) (by exact splitCrowded 1032 [1020,1024,1028,1032] [1036,1040,1045,1049] (by apply splitCrowded 1024 [1020,1024] [1028,1032] <;> decide +kernel) (by apply splitCrowded 1040 [1036,1040] [1045,1049] <;> decide +kernel)))

private def rows20to21 : List Row :=
  [mark 61 1 35,mark 36 2 6,mark 38 2 6,mark 40 2 12,
   mark 25 4 6,mark 20 5 4,pin 225 5 210]
private def layer20to21 : List Row :=
  [mark 41 1 6,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 25,
   mark 62 1 29,mark 63 1 33,mark 64 1 10,mark 31 2 14,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 37 2 36,mark 38 2 11,mark 39 2 26,mark 41 2 42,
   mark 25 3 9,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 33,mark 31 3 17,mark 20 4 3,mark 21 4 11,
   mark 22 4 9,mark 23 4 25,mark 24 4 4,mark 25 4 5]
private theorem part20to21 : Slice 20 21 19 1000 1049 :=
  slices (h:=1401) rows20to21 layer20to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    20 19 [52] [16,19,20] [1002,1005,1008,1012,1016,1020,1024,1029,1034,1040,1046,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 49 [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1020 [1002,1005,1008,1012,1016,1020] [1024,1029,1034,1040,1046,1049] (by apply splitCrowded 1008 [1002,1005,1008] [1012,1016,1020] <;> decide +kernel) (by apply splitCrowded 1034 [1024,1029,1034] [1040,1046,1049] <;> decide +kernel))

theorem band20 : FiniteCuts19227.Band 20 20 1000 1049 :=
  combine (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.VisibleWindow

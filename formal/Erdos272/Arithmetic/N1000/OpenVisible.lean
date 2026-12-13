module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16to16 : List Row :=
  [mark 40 1 1,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 56 1 20,mark 57 1 35,
   mark 58 1 4,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,mark 64 1 32,mark 66 1 5,mark 67 1 35,
   mark 26 2 6,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 11,mark 15 3 7,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 3 20,mark 26 3 6,pin 225 4 389]
private def layer16to16 : List Row :=
  [mark 44 1 18,mark 55 1 42,mark 58 1 24,mark 65 1 59]
private theorem part16to16 : Slice 16 16 11 1000 1049 :=
  slices (h:=1701) rows16to16 layer16to16 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    15 11 [706,1133,1271,1282] [15,16] [1001,1003,1005,1008,1010,1012,1015,1018,1021,1024,1027,1030,1034,1038,1043,1048,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 49 [31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1018 [1001,1003,1005,1008,1010,1012,1015,1018] [1021,1024,1027,1030,1034,1038,1043,1048,1049] (by exact splitCrowded 1008 [1001,1003,1005,1008] [1010,1012,1015,1018] (by apply splitCrowded 1003 [1001,1003] [1005,1008] <;> decide +kernel) (by apply splitCrowded 1012 [1010,1012] [1015,1018] <;> decide +kernel)) (by exact splitCrowded 1030 [1021,1024,1027,1030] [1034,1038,1043,1048,1049] (by apply splitCrowded 1024 [1021,1024] [1027,1030] <;> decide +kernel) (by exact splitCrowded 1038 [1034,1038] [1043,1048,1049] (by decide +kernel) (by apply splitCrowded 1043 [1043] [1048,1049] <;> decide +kernel))))

private def rows16to17 : List Row :=
  [mark 44 1 18,mark 49 1 46,mark 61 1 60,mark 63 1 33,
   mark 26 2 4,mark 32 2 1,mark 33 2 19,mark 35 2 28,
   mark 36 2 6,mark 40 2 12,mark 41 2 7,mark 23 3 25,
   mark 24 3 4,mark 25 3 14,pin 225 4 382]
private def layer16to17 : List Row :=
  [mark 41 1 41,mark 42 1 1,mark 43 1 43,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 1,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 62 1 29,mark 64 1 32,
   mark 65 1 59,mark 66 1 5,mark 67 1 41,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 34 2 15,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 16 3 8,mark 17 3 18,mark 18 3 3,mark 19 3 19,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 25 3 7,
   mark 26 3 7]
private theorem part16to17 : Slice 16 17 15 1000 1049 :=
  slices (h:=1700) rows16to17 layer16to17 [10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    16 15 [161] [15,16] [1002,1006,1010,1014,1019,1024,1029,1034,1040,1047,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 50 [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1019 [1002,1006,1010,1014,1019] [1024,1029,1034,1040,1047,1049] (by exact splitCrowded 1006 [1002,1006] [1010,1014,1019] (by decide +kernel) (by apply splitCrowded 1010 [1010] [1014,1019] <;> decide +kernel)) (by exact splitCrowded 1034 [1024,1029,1034] [1040,1047,1049] (by apply splitCrowded 1024 [1024] [1029,1034] <;> decide +kernel) (by apply splitCrowded 1040 [1040] [1047,1049] <;> decide +kernel)))

theorem band16 : FiniteCuts19227.Band 16 16 1000 1049 :=
  combine (by decide) (by decide) (by decide) part16to16 part16to17

end JSP233.VisibleWindow

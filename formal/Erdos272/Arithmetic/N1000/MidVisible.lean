module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19to19 : List Row :=
  [mark 43 1 6,mark 44 1 18,mark 46 1 21,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 52 1 22,mark 53 1 60,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 59 1 70,
   mark 62 1 29,mark 63 1 10,mark 64 1 32,mark 67 1 67,
   mark 68 1 30,mark 31 2 8,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 23,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 23 3 13,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 22,
   mark 17 4 18,mark 18 4 3,mark 19 4 19,mark 20 4 6,
   mark 21 4 11,mark 22 4 9,mark 23 4 13,pin 225 5 261,
   pin 225 6 17]
private def layer19to19 : List Row :=
  [mark 45 1 21,mark 47 1 53,mark 51 1 32,mark 54 1 9,
   mark 58 1 27,mark 61 1 60,mark 63 1 23,mark 65 1 59,
   mark 66 1 5,mark 69 1 13,mark 35 2 28,mark 39 2 4,
   mark 43 2 38]
private theorem part19to19 : Slice 19 19 14 1000 1049 :=
  slices (h:=1665) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    18 14 [528,1039,1248,1332] [13,16,19] [1001,1003,1006,1008,1011,1014,1017,1020,1024,1028,1032,1036,1041,1046,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 50 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1017 [1001,1003,1006,1008,1011,1014,1017] [1020,1024,1028,1032,1036,1041,1046,1049] (by exact splitCrowded 1006 [1001,1003,1006] [1008,1011,1014,1017] (by decide +kernel) (by apply splitCrowded 1011 [1008,1011] [1014,1017] <;> decide +kernel)) (by exact splitCrowded 1032 [1020,1024,1028,1032] [1036,1041,1046,1049] (by apply splitCrowded 1024 [1020,1024] [1028,1032] <;> decide +kernel) (by apply splitCrowded 1041 [1036,1041] [1046,1049] <;> decide +kernel)))

private def rows19to20 : List Row :=
  [mark 46 1 21,mark 54 1 9,mark 61 1 12,mark 41 2 3,
   mark 29 3 6,mark 23 4 4,pin 225 5 255]
private def layer19to20 : List Row :=
  [mark 43 1 28,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 48,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 42,mark 31 2 5,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 45,mark 42 2 1,mark 43 2 16,mark 23 3 2,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 27,mark 31 3 25,mark 18 4 3,
   mark 19 4 19,mark 20 4 6,mark 21 4 11,mark 22 4 9,
   mark 23 4 21]
private theorem part19to20 : Slice 19 20 18 1000 1049 :=
  slices (h:=1574) rows19to20 layer19to20 [12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    19 18 [41] [15,18,19] [1002,1006,1010,1014,1019,1024,1029,1035,1041,1048,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 51 [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1019 [1002,1006,1010,1014,1019] [1024,1029,1035,1041,1048,1049] (by apply splitCrowded 1006 [1002,1006] [1010,1014,1019] <;> decide +kernel) (by apply splitCrowded 1035 [1024,1029,1035] [1041,1048,1049] <;> decide +kernel))

theorem band19 : FiniteCuts19227.Band 19 19 1000 1049 :=
  combine (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.VisibleWindow

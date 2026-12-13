module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18to18 : List Row :=
  [mark 45 1 21,mark 46 1 21,mark 47 1 51,mark 48 1 8,
   mark 49 1 46,mark 52 1 22,mark 53 1 60,mark 55 1 42,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 62 1 29,
   mark 64 1 32,mark 65 1 59,mark 66 1 5,mark 67 1 67,
   mark 68 1 25,mark 29 2 21,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 48,mark 42 2 1,mark 43 2 2,mark 19 3 10,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 12,mark 16 4 8,mark 17 4 18,
   mark 18 4 3,mark 19 4 10,pin 225 4 174,pin 225 5 159]
private def layer18to18 : List Row :=
  [mark 43 1 42,mark 44 1 18,mark 47 1 2,mark 50 1 15,
   mark 51 1 32,mark 54 1 9,mark 56 1 20,mark 61 1 60,
   mark 63 1 33]
private theorem part18to18 : Slice 18 18 13 1000 1049 :=
  slices (h:=1702) rows18to18 layer18to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68]
    17 13 [618,1133,1275,1326] [13,18] [1002,1005,1008,1011,1015,1019,1023,1028,1033,1038,1044,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] (by decide +kernel) (by apply splitCells 50 [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1019 [1002,1005,1008,1011,1015,1019] [1023,1028,1033,1038,1044,1049] (by apply splitCrowded 1008 [1002,1005,1008] [1011,1015,1019] <;> decide +kernel) (by apply splitCrowded 1033 [1023,1028,1033] [1038,1044,1049] <;> decide +kernel))

private def rows18to19 : List Row :=
  [mark 45 1 21,mark 53 1 22,mark 38 2 14,mark 29 3 8,
   mark 21 4 6,pin 225 4 107,pin 225 5 204]
private def layer18to19 : List Row :=
  [mark 43 1 19,mark 44 1 18,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 38,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 59,mark 66 1 5,mark 67 1 67,mark 68 1 30,
   mark 69 1 17,mark 31 2 28,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 3,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 24,mark 21 3 2,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 25,mark 31 3 3,
   mark 17 4 18,mark 18 4 3,mark 19 4 19,mark 20 4 6,
   mark 21 4 4]
private theorem part18to19 : Slice 18 19 17 1000 1049 :=
  slices (h:=1702) rows18to19 layer18to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    18 17 [41] [15,18] [1001,1003,1005,1008,1010,1012,1015,1018,1021,1024,1028,1032,1036,1040,1045,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 50 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1018 [1001,1003,1005,1008,1010,1012,1015,1018] [1021,1024,1028,1032,1036,1040,1045,1049] (by apply splitCrowded 1008 [1001,1003,1005,1008] [1010,1012,1015,1018] <;> decide +kernel) (by apply splitCrowded 1032 [1021,1024,1028,1032] [1036,1040,1045,1049] <;> decide +kernel))

theorem band18 : FiniteCuts19227.Band 18 18 1000 1049 :=
  combine (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.VisibleWindow

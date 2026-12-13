module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17to17 : List Row :=
  [mark 41 1 39,mark 42 1 1,mark 44 1 18,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 53 1 49,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,mark 64 1 32,mark 65 1 59,mark 66 1 5,
   mark 67 1 43,mark 26 2 3,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 9,
   mark 16 3 6,mark 17 3 18,mark 18 3 3,mark 19 3 19,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 9,mark 16 4 2,
   pin 225 4 380]
private def layer17to17 : List Row :=
  [mark 43 1 43,mark 45 1 21,mark 46 1 21,mark 51 1 32,
   mark 52 1 22,mark 53 1 12]
private theorem part17to17 : Slice 17 17 12 1000 1049 :=
  slices (h:=1700) rows17to17 layer17to17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    16 12 [698,1133,1275,1279] [14,17] [1002,1005,1008,1012,1016,1020,1025,1030,1035,1041,1047,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 49 [31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1020 [1002,1005,1008,1012,1016,1020] [1025,1030,1035,1041,1047,1049] (by apply splitCrowded 1008 [1002,1005,1008] [1012,1016,1020] <;> decide +kernel) (by apply splitCrowded 1035 [1025,1030,1035] [1041,1047,1049] <;> decide +kernel))

private def rows17to18 : List Row :=
  [mark 46 1 21,mark 59 1 27,mark 31 2 5,mark 41 2 12,
   mark 26 3 11,pin 225 4 365,pin 225 5 5]
private def layer17to18 : List Row :=
  [mark 41 1 36,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 43,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,mark 64 1 32,mark 65 1 59,mark 66 1 5,
   mark 67 1 53,mark 27 2 17,mark 28 2 10,mark 29 2 33,
   mark 31 2 25,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 16 3 8,mark 17 3 18,
   mark 18 3 3,mark 19 3 19,mark 20 3 6,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 27 3 3]
private theorem part17to18 : Slice 17 18 16 1000 1049 :=
  slices (h:=1700) rows17to18 layer17to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    17 16 [48] [15,17] [1005,1011,1018,1025,1032,1040,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 49 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 1018 [1005,1011,1018] [1025,1032,1040,1049] <;> decide +kernel)

theorem band17 : FiniteCuts19227.Band 17 17 1000 1049 :=
  combine (by decide) (by decide) (by decide) part17to17 part17to18

end JSP233.VisibleWindow

module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows15to15 : List Row :=
  [mark 41 1 142,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 31,mark 17 2 1,
   mark 18 2 3,mark 19 2 19,mark 20 2 6,mark 21 2 11,
   mark 22 2 9,mark 23 2 25,mark 24 2 4,mark 25 2 20,
   mark 26 2 11,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 3,mark 14 3 5,mark 15 3 7,
   mark 16 3 8,mark 17 3 17,pin 225 4 489]
private def layer15to15 : List Row :=
  []
private theorem part15to15 : Slice 15 15 10 1000 1049 :=
  slices (h:=1701) rows15to15 layer15to15 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    14 10 [850,1134,1182,1185] [15] [1004,1008,1013,1019,1025,1031,1038,1045,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 50 [32,33,34,35,36,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1019 [1004,1008,1013,1019] [1025,1031,1038,1045,1049] (by apply splitCrowded 1008 [1004,1008] [1013,1019] <;> decide +kernel) (by exact splitCrowded 1031 [1025,1031] [1038,1045,1049] (by decide +kernel) (by apply splitCrowded 1038 [1038] [1045,1049] <;> decide +kernel)))

private def rows15to16 : List Row :=
  [mark 38 1 3,mark 39 1 26,mark 40 1 12,mark 47 1 53,
   mark 49 1 46,mark 51 1 32,mark 57 1 35,mark 58 1 27,
   mark 63 1 33,mark 64 1 20,mark 24 2 4,mark 27 2 19,
   mark 29 2 33,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 15 3 7,mark 16 3 8,mark 17 3 18,
   mark 18 3 3,mark 19 3 19,mark 20 3 6,mark 21 3 11,
   mark 22 3 9,mark 23 3 15,pin 225 4 429]
private def layer15to16 : List Row :=
  [mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 48 1 8,mark 50 1 15,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 64 1 13,mark 65 1 59,mark 23 2 11,mark 25 2 20,
   mark 26 2 11,mark 28 2 10,mark 31 2 30,mark 36 2 6,
   mark 37 2 36,mark 38 2 14]
private theorem part15to16 : Slice 15 16 14 1000 1049 :=
  slices (h:=1701) rows15to16 layer15to16 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    15 14 [291] [14,15] [1005,1011,1017,1024,1031,1038,1046,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 49 [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1024 [1005,1011,1017,1024] [1031,1038,1046,1049] (by apply splitCrowded 1011 [1005,1011] [1017,1024] <;> decide +kernel) (by apply splitCrowded 1038 [1031,1038] [1046,1049] <;> decide +kernel))

theorem band15 : FiniteCuts19227.Band 15 15 1000 1049 :=
  combine (by decide) (by decide) (by decide) part15to15 part15to16

end JSP233.VisibleWindow

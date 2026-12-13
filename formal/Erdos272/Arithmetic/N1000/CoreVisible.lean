module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21to21 : List Row :=
  [mark 42 1 1,mark 46 1 21,mark 48 1 8,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 56 1 20,
   mark 57 1 35,mark 59 1 69,mark 61 1 60,mark 62 1 29,
   mark 63 1 1,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 41 2 21,mark 25 3 12,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 33,mark 31 3 10,mark 20 4 3,
   mark 21 4 11,mark 22 4 9,mark 23 4 25,mark 24 4 4,
   mark 25 4 8,mark 20 5 4,pin 225 5 200]
private def layer21to21 : List Row :=
  [mark 41 1 22,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 47 1 53,mark 49 1 46,mark 50 1 15,mark 55 1 42,
   mark 58 1 27,mark 59 1 1,mark 31 2 21,mark 32 2 16,
   mark 33 2 19,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 6]
private theorem part21to21 : Slice 21 21 16 1000 1049 :=
  slices (h:=1349) rows21to21 layer21to21 [13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    20 16 [383,744,1010,1078] [14,17,18,19,21] [1000,1001,1002,1004,1006,1008,1010,1012,1014,1016,1019,1022,1025,1028,1032,1036,1040,1044,1048,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] (by decide +kernel) (by apply splitCells 49 [35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1016 [1000,1001,1002,1004,1006,1008,1010,1012,1014,1016] [1019,1022,1025,1028,1032,1036,1040,1044,1048,1049] (by exact splitCrowded 1006 [1000,1001,1002,1004,1006] [1008,1010,1012,1014,1016] (by exact splitCrowded 1001 [1000,1001] [1002,1004,1006] (by decide +kernel) (by apply splitCrowded 1002 [1002] [1004,1006] <;> decide +kernel)) (by exact splitCrowded 1010 [1008,1010] [1012,1014,1016] (by decide +kernel) (by apply splitCrowded 1012 [1012] [1014,1016] <;> decide +kernel))) (by exact splitCrowded 1032 [1019,1022,1025,1028,1032] [1036,1040,1044,1048,1049] (by exact splitCrowded 1022 [1019,1022] [1025,1028,1032] (by decide +kernel) (by apply splitCrowded 1025 [1025] [1028,1032] <;> decide +kernel)) (by exact splitCrowded 1040 [1036,1040] [1044,1048,1049] (by decide +kernel) (by apply splitCrowded 1044 [1044] [1048,1049] <;> decide +kernel))))

private def rows21to22 : List Row :=
  [mark 46 1 21,mark 51 1 18,mark 58 1 27,mark 39 2 12,
   mark 41 2 5,mark 29 3 6,mark 31 3 15,mark 21 5 7,
   pin 225 5 171,pin 225 6 5]
private def layer21to22 : List Row :=
  [mark 41 1 44,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 14,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 59 1 70,mark 61 1 49,mark 31 2 15,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 14,mark 40 2 12,
   mark 25 3 16,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 27,mark 21 4 5,mark 22 4 9,mark 23 4 25,
   mark 24 4 4,mark 25 4 4]
private theorem part21to22 : Slice 21 22 20 1000 1049 :=
  slices (h:=1284) rows21to22 layer21to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    21 20 [70] [17,20,21] [1002,1005,1008,1011,1015,1019,1023,1027,1032,1037,1042,1047,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1019 [1002,1005,1008,1011,1015,1019] [1023,1027,1032,1037,1042,1047,1049] (by apply splitCrowded 1008 [1002,1005,1008] [1011,1015,1019] <;> decide +kernel) (by exact splitCrowded 1032 [1023,1027,1032] [1037,1042,1047,1049] (by decide +kernel) (by apply splitCrowded 1042 [1037,1042] [1047,1049] <;> decide +kernel)))

theorem band21 : FiniteCuts19227.Band 21 21 1000 1049 :=
  combine (by decide) (by decide) (by decide) part21to21 part21to22

end JSP233.VisibleWindow

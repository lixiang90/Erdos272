module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23to23 : List Row :=
  [mark 42 1 1,mark 43 1 43,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 49 1 46,mark 51 1 32,mark 52 1 22,
   mark 54 1 9,mark 55 1 42,mark 57 1 35,mark 58 1 4,
   mark 28 3 6,mark 29 3 33,mark 31 3 8,mark 22 4 8,
   mark 23 4 25,mark 24 4 4,mark 25 4 20,mark 22 5 2,
   pin 225 5 124,pin 225 6 22]
private def layer23to23 : List Row :=
  [mark 40 1 4,mark 41 1 48,mark 44 1 18,mark 48 1 8,
   mark 50 1 15,mark 53 1 60,mark 56 1 20,mark 58 1 23,
   mark 59 1 62,mark 31 2 23,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 8,mark 26 3 11,
   mark 27 3 19,mark 28 3 5]
private theorem part23to23 : Slice 23 23 18 1000 1049 :=
  slices (h:=1197) rows23to23 layer23to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    22 18 [337,601,861,956] [14,18,20,23] [1002,1005,1008,1011,1014,1018,1022,1026,1030,1034,1039,1044,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 47 [34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1018 [1002,1005,1008,1011,1014,1018] [1022,1026,1030,1034,1039,1044,1049] (by exact splitCrowded 1008 [1002,1005,1008] [1011,1014,1018] (by apply splitCrowded 1002 [1002] [1005,1008] <;> decide +kernel) (by apply splitCrowded 1011 [1011] [1014,1018] <;> decide +kernel)) (by exact splitCrowded 1030 [1022,1026,1030] [1034,1039,1044,1049] (by apply splitCrowded 1022 [1022] [1026,1030] <;> decide +kernel) (by apply splitCrowded 1039 [1034,1039] [1044,1049] <;> decide +kernel)))

private def rows23to24 : List Row :=
  [mark 55 1 6,mark 59 1 61,mark 39 2 1,mark 40 2 12,
   mark 41 2 14,mark 31 3 13,mark 32 3 7,mark 23 5 8,
   mark 24 5 4,mark 25 5 1,pin 225 6 105]
private def layer23to24 : List Row :=
  [mark 41 1 35,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 36,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 32 2 9,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 25,mark 27 3 10,mark 28 3 10,
   mark 29 3 33,mark 31 3 18,mark 25 4 19,mark 26 4 11,
   mark 27 4 9,mark 23 5 18]
private theorem part23to24 : Slice 23 24 22 1000 1049 :=
  slices (h:=1155) rows23to24 layer23to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    23 22 [75] [20,23] [1002,1005,1008,1011,1014,1017,1020,1024,1028,1032,1036,1040,1044,1048,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 47 [35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1020 [1002,1005,1008,1011,1014,1017,1020] [1024,1028,1032,1036,1040,1044,1048,1049] (by apply splitCrowded 1008 [1002,1005,1008] [1011,1014,1017,1020] <;> decide +kernel) (by apply splitCrowded 1036 [1024,1028,1032,1036] [1040,1044,1048,1049] <;> decide +kernel))

theorem band23 : FiniteCuts19227.Band 23 23 1000 1049 :=
  combine (by decide) (by decide) (by decide) part23to23 part23to24

end JSP233.VisibleWindow

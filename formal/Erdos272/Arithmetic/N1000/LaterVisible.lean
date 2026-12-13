module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows24to24 : List Row :=
  [mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 48 1 8,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 54 1 9,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 7,mark 39 2 3,mark 31 3 8,
   mark 32 3 6,mark 24 4 4,mark 25 4 20,mark 26 4 11,
   mark 27 4 6,mark 23 5 25,pin 225 5 36,pin 225 6 80]
private def layer24to24 : List Row :=
  [mark 41 1 32,mark 42 1 1,mark 46 1 21,mark 49 1 46,
   mark 53 1 60,mark 55 1 42,mark 32 2 11,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 23,mark 40 2 12,mark 41 2 17,
   mark 27 3 14,mark 28 3 10,mark 29 3 33,mark 31 3 22]
private theorem part24to24 : Slice 24 24 19 1000 1049 :=
  slices (h:=1182) rows24to24 layer24to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    23 19 [386,602,806,945] [14,19,24] [1003,1007,1011,1015,1020,1025,1030,1035,1040,1046,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 48 [35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1020 [1003,1007,1011,1015,1020] [1025,1030,1035,1040,1046,1049] (by apply splitCrowded 1007 [1003,1007] [1011,1015,1020] <;> decide +kernel) (by apply splitCrowded 1035 [1025,1030,1035] [1040,1046,1049] <;> decide +kernel))

private def rows24to25 : List Row :=
  [mark 44 1 17,mark 49 1 46,mark 59 1 7,mark 39 2 11,
   mark 40 2 12,mark 41 2 16,mark 32 3 16,mark 33 3 5,
   mark 27 4 3,mark 28 4 10,mark 29 4 5,mark 24 6 4,
   pin 225 6 80]
private def layer24to25 : List Row :=
  [mark 41 1 33,mark 42 1 1,mark 43 1 43,mark 44 1 1,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 33 2 15,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 15,
   mark 29 3 28,mark 31 3 30,mark 25 4 3,mark 26 4 11,
   mark 27 4 16,mark 25 5 17]
private theorem part24to25 : Slice 24 25 23 1000 1049 :=
  slices (h:=1076) rows24to25 layer24to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    24 23 [93] [23,24] [1002,1005,1008,1011,1014,1017,1020,1024,1028,1032,1036,1040,1044,1048,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 48 [36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1020 [1002,1005,1008,1011,1014,1017,1020] [1024,1028,1032,1036,1040,1044,1048,1049] (by apply splitCrowded 1008 [1002,1005,1008] [1011,1014,1017,1020] <;> decide +kernel) (by apply splitCrowded 1036 [1024,1028,1032,1036] [1040,1044,1048,1049] <;> decide +kernel))

theorem band24 : FiniteCuts19227.Band 24 24 1000 1049 :=
  combine (by decide) (by decide) (by decide) part24to24 part24to25

end JSP233.VisibleWindow

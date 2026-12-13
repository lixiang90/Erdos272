module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25to25 : List Row :=
  [mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 34,mark 35 2 1,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 26,
   mark 29 3 26,mark 31 3 30,mark 32 3 16,mark 33 3 10,
   mark 25 4 2,mark 26 4 11,mark 27 4 19,mark 28 4 10,
   mark 29 4 8,mark 25 5 18,mark 24 6 4,pin 225 6 85]
private def layer25to25 : List Row :=
  [mark 41 1 22,mark 42 1 1,mark 33 2 9,mark 34 2 15,
   mark 35 2 28]
private theorem part25to25 : Slice 25 25 20 1000 1049 :=
  slices (h:=1108) rows25to25 layer25to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    24 20 [529,685,830,886] [16,25] [1001,1004,1008,1012,1016,1020,1024,1028,1033,1038,1043,1048,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 48 [36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1020 [1001,1004,1008,1012,1016,1020] [1024,1028,1033,1038,1043,1048,1049] (by apply splitCrowded 1008 [1001,1004,1008] [1012,1016,1020] <;> decide +kernel) (by apply splitCrowded 1033 [1024,1028,1033] [1038,1043,1048,1049] <;> decide +kernel))

private def rows25to26 : List Row :=
  [mark 47 1 16,mark 51 1 32,mark 55 1 42,mark 39 2 22,
   mark 31 3 7,mark 32 3 16,mark 28 4 9,mark 29 4 4,
   mark 25 5 8,mark 27 5 5,pin 225 6 57]
private def layer25to26 : List Row :=
  [mark 39 1 4,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 37,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 56 1 20,
   mark 57 1 25,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 29 3 29,
   mark 31 3 24,mark 26 4 11,mark 27 4 14,mark 28 4 2,
   mark 25 5 12]
private theorem part25to26 : Slice 25 26 24 1000 1049 :=
  slices (h:=1009) rows25to26 layer25to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    25 24 [92] [25] [1008,1017,1026,1035,1044,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band25 : FiniteCuts19227.Band 25 25 1000 1049 :=
  combine (by decide) (by decide) (by decide) part25to25 part25to26

end JSP233.VisibleWindow

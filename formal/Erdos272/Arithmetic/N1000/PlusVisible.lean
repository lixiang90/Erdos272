module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26to26 : List Row :=
  [mark 41 1 47,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 7,mark 33 2 10,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 2,
   mark 29 3 25,mark 31 3 30,mark 32 3 16,mark 33 3 9,
   mark 26 4 11,mark 27 4 13,mark 28 4 10,mark 29 4 9,
   mark 25 5 20,mark 27 5 7,pin 225 6 66]
private def layer26to26 : List Row :=
  []
private theorem part26to26 : Slice 26 26 21 1000 1049 :=
  slices (h:=1062) rows26to26 layer26to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    25 21 [528,705,794,848] [18,26] [1002,1006,1010,1014,1018,1022,1026,1030,1035,1040,1046,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 48 [36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1022 [1002,1006,1010,1014,1018,1022] [1026,1030,1035,1040,1046,1049] (by apply splitCrowded 1010 [1002,1006,1010] [1014,1018,1022] <;> decide +kernel) (by apply splitCrowded 1035 [1026,1030,1035] [1040,1046,1049] <;> decide +kernel))

private def rows26to27 : List Row :=
  [mark 49 1 6,mark 52 1 22,mark 57 1 32,mark 39 2 13,
   mark 40 2 12,mark 41 2 11,mark 33 3 2,mark 29 4 11,
   mark 26 5 5,mark 26 6 4,pin 225 6 42]
private def layer26to27 : List Row :=
  [mark 41 1 37,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 40,mark 50 1 15,mark 51 1 32,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 33 2 12,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 13,mark 29 3 6,mark 31 3 30,
   mark 32 3 16,mark 33 3 5,mark 26 4 2,mark 27 4 1,
   mark 28 4 10,mark 29 4 17,mark 27 5 18]
private theorem part26to27 : Slice 26 27 25 1000 1049 :=
  slices (h:=1001) rows26to27 layer26to27 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    26 25 [79] [26] [1017,1035,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 37 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36] [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band26 : FiniteCuts19227.Band 26 26 1000 1049 :=
  combine (by decide) (by decide) (by decide) part26to26 part26to27

end JSP233.VisibleWindow

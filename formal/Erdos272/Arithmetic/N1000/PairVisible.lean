module

public import Erdos272.Certificates.N1000.VisibleBands

@[expose] public section
namespace JSP233.VisibleWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22to22 : List Row :=
  [mark 45 1 8,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 51 1 32,mark 54 1 9,mark 55 1 42,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 25 3 18,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 12,
   mark 21 4 6,mark 22 4 9,mark 23 4 25,mark 24 4 4,
   mark 25 4 2,mark 21 5 6,pin 225 5 174]
private def layer22to22 : List Row :=
  [mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 13,mark 46 1 21,mark 50 1 15,mark 52 1 22,
   mark 53 1 60,mark 56 1 20,mark 61 1 39,mark 31 2 18,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12]
private theorem part22to22 : Slice 22 22 17 1000 1049 :=
  slices (h:=1272) rows22to22 layer22to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    21 17 [335,654,953,1017] [14,17,19,20,22] [1001,1003,1005,1008,1011,1014,1017,1020,1024,1028,1032,1036,1040,1044,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1017 [1001,1003,1005,1008,1011,1014,1017] [1020,1024,1028,1032,1036,1040,1044,1049] (by exact splitCrowded 1005 [1001,1003,1005] [1008,1011,1014,1017] (by apply splitCrowded 1001 [1001] [1003,1005] <;> decide +kernel) (by apply splitCrowded 1011 [1008,1011] [1014,1017] <;> decide +kernel)) (by exact splitCrowded 1032 [1020,1024,1028,1032] [1036,1040,1044,1049] (by apply splitCrowded 1024 [1020,1024] [1028,1032] <;> decide +kernel) (by apply splitCrowded 1040 [1036,1040] [1044,1049] <;> decide +kernel)))

private def rows22to23 : List Row :=
  [mark 42 1 1,mark 50 1 15,mark 51 1 32,mark 54 1 9,
   mark 59 1 22,mark 38 2 17,mark 39 2 10,mark 40 2 12,
   mark 31 3 1,mark 32 3 10,mark 26 4 2,mark 27 4 18,
   mark 22 6 4,pin 225 6 130]
private def layer22to23 : List Row :=
  [mark 41 1 11,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 52 1 22,mark 53 1 60,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 48,mark 61 1 59,
   mark 32 2 6,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 39 2 16,mark 41 2 37,
   mark 27 3 2,mark 28 3 10,mark 29 3 33,mark 31 3 29,
   mark 23 4 7,mark 24 4 4,mark 25 4 20,mark 26 4 9,
   mark 22 5 6,mark 23 5 18]
private theorem part22to23 : Slice 22 23 21 1000 1049 :=
  slices (h:=1248) rows22to23 layer22to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    22 21 [88] [18,22] [1001,1003,1006,1008,1011,1014,1017,1020,1023,1026,1029,1032,1036,1040,1044,1048,1049]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1020 [1001,1003,1006,1008,1011,1014,1017,1020] [1023,1026,1029,1032,1036,1040,1044,1048,1049] (by apply splitCrowded 1008 [1001,1003,1006,1008] [1011,1014,1017,1020] <;> decide +kernel) (by apply splitCrowded 1032 [1023,1026,1029,1032] [1036,1040,1044,1048,1049] <;> decide +kernel))

theorem band22 : FiniteCuts19227.Band 22 22 1000 1049 :=
  combine (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.VisibleWindow

module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows11to11 : List Row :=
  [mark 27 1 4,mark 28 1 10,mark 29 1 33,mark 31 1 30,
   mark 32 1 16,mark 33 1 19,mark 34 1 15,mark 35 1 28,
   mark 36 1 6,mark 37 1 36,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 58 1 521,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 7,
   mark 10 2 3,mark 11 2 11,mark 12 2 2,mark 13 2 12,
   mark 14 2 5,mark 15 2 7,mark 16 2 8,mark 17 2 18,
   mark 18 2 3,mark 19 2 19,mark 20 2 6,mark 21 2 11,
   mark 22 2 9,mark 23 2 25,mark 24 2 4,mark 25 2 20,
   mark 26 2 11,mark 27 2 15,pin 225 4 801]
private def layer11to11 : List Row :=
  []
private theorem part11to11 : Slice 11 11 6 950 999 :=
  slices (h:=2021) rows11to11 layer11to11 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,58,59,61,62,63,64,65]
    10 6 [1010,1203,1209,1210] [11] [970,993,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 27 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [27,28,29,31,32,33,34,35,36,37,38,39,40,58,59,61,62,63,64,65] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 970 [970] [993,999] <;> decide +kernel)

private def rows11to12 : List Row :=
  [mark 34 1 9,mark 52 1 425,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 11 2 11,
   mark 12 2 2,mark 13 2 12,mark 14 2 5,mark 15 2 7,
   mark 16 2 8,mark 17 2 18,mark 18 2 3,mark 19 2 19,
   mark 20 2 6,mark 21 2 11,mark 22 2 9,mark 23 2 25,
   mark 24 2 4,mark 25 2 20,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 17,pin 225 4 688]
private def layer11to12 : List Row :=
  [mark 33 1 3,mark 34 1 6,mark 35 1 28,mark 58 1 27,
   mark 59 1 70,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 32,mark 65 1 59,mark 66 1 5,mark 67 1 56]
private theorem part11to12 : Slice 11 12 10 950 999 :=
  slices (h:=2021) rows11to12 layer11to12 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    11 10 [603] [11] [968,988,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 56 [29,31,32,33,34,35,52,53,54,55] [56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 968 [968] [988,999] <;> decide +kernel)

theorem band11 : FiniteCuts19227.Band 11 11 950 999 :=
  combine (by decide) (by decide) (by decide) part11to11 part11to12

end JSP233.MarginWindow

module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows11to11 : List Row :=
  [mark 10 2 3,mark 11 2 11,mark 12 2 2,mark 13 2 12,
   mark 14 2 5,mark 15 2 7,mark 16 2 8,mark 17 2 18,
   mark 18 2 3,mark 19 2 19,mark 20 2 6,mark 21 2 11,
   mark 22 2 9,mark 23 2 25,mark 24 2 4,mark 25 2 20,
   mark 26 2 11,mark 27 2 19,mark 28 1 3,mark 28 2 7,
   mark 29 1 33,mark 31 1 30,mark 48 1 388,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,mark 64 1 32,mark 65 1 5,pin 225 5 790]
private def layer11to11 : List Row :=
  []
private theorem part11to11 : Slice ChainPanel.latest 11 11 6 775 799 :=
  slices ChainPanel.latest (h:=2021) (ρ:=13) rows11to11 layer11to11 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    10 6 [1010,1214,1220,1221] [11] [783,792,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 28 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] [28,29,31,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 783 [783] [792,799] <;> decide +kernel)

private def rows11to12 : List Row :=
  [mark 11 2 11,mark 12 2 2,mark 13 2 12,mark 14 2 5,
   mark 15 2 7,mark 16 2 8,mark 17 2 18,mark 18 2 3,
   mark 19 2 19,mark 20 2 6,mark 21 2 11,mark 22 2 9,
   mark 23 2 25,mark 24 2 4,mark 25 2 20,mark 26 2 11,
   mark 27 2 19,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 3,mark 42 1 185,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 52 1 22,mark 53 1 60,mark 55 1 42,
   mark 57 1 35,mark 61 1 44,mark 66 1 5,mark 67 1 42,
   pin 225 5 683]
private def layer11to12 : List Row :=
  [mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 54 1 9,mark 56 1 20,mark 58 1 27,mark 59 1 70,
   mark 61 1 17,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 59]
private theorem part11to12 : Slice ChainPanel.latest 11 12 10 775 799 :=
  slices ChainPanel.latest (h:=2021) (ρ:=19) rows11to12 layer11to12 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    11 10 [613] [11] [782,790,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 52 [29,31,32,33,34,42,43,44,45,46,47,48,49,50,51] [52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 782 [782] [790,799] <;> decide +kernel)

theorem band11 : FiniteCuts19227.Band 11 11 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part11to11 part11to12

end JSP233.OffsetWindow

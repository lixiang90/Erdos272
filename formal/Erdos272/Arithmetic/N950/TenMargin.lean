module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows10to10 : List Row :=
  [mark 16 1 3,mark 17 1 18,mark 18 1 3,mark 19 1 19,
   mark 20 1 6,mark 21 1 11,mark 22 1 9,mark 23 1 25,
   mark 24 1 4,mark 25 1 20,mark 26 1 11,mark 27 1 19,
   mark 28 1 10,mark 29 1 33,mark 31 1 30,mark 32 1 16,
   mark 33 1 19,mark 34 1 15,mark 35 1 28,mark 36 1 6,
   mark 37 1 36,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 67 1 458,mark 9 2 6,
   mark 10 2 3,mark 11 2 11,mark 12 2 2,mark 13 2 12,
   mark 14 2 5,mark 15 2 7,mark 16 2 5,pin 225 4 943]
private def layer10to10 : List Row :=
  []
private theorem part10to10 : Slice 10 10 5 950 999 :=
  slices (h:=2021) rows10to10 layer10to10 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,67]
    10 5 [1010,1067,1068,1072] [10] [978,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 27 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,67] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows10to11 : List Row :=
  [mark 58 1 191,mark 10 2 3,mark 11 2 11,mark 12 2 2,
   mark 13 2 12,mark 14 2 5,mark 15 2 7,mark 16 2 8,
   mark 17 2 18,mark 18 2 3,mark 19 2 19,mark 20 2 6,
   mark 21 2 1,pin 225 4 895]
private def layer10to11 : List Row :=
  [mark 21 1 11,mark 22 1 9,mark 23 1 25,mark 24 1 4,
   mark 25 1 20,mark 26 1 11,mark 27 1 19,mark 28 1 10,
   mark 29 1 33,mark 31 1 30,mark 32 1 16,mark 33 1 19,
   mark 34 1 15,mark 35 1 28,mark 36 1 6,mark 37 1 36,
   mark 38 1 17,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 67 1 315]
private theorem part10to11 : Slice 10 11 9 950 999 :=
  slices (h:=2021) rows10to11 layer10to11 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,58,67]
    10 9 [197] [10] [973,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 28 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] [28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,58,67] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band10 : FiniteCuts19227.Band 10 10 950 999 :=
  combine (by decide) (by decide) (by decide) part10to10 part10to11

end JSP233.MarginWindow

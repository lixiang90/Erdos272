module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows9to9 : List Row :=
  [mark 8 1 4,mark 9 1 6,mark 10 1 3,mark 11 1 11,
   mark 12 1 2,mark 13 1 12,mark 14 1 5,mark 15 1 7,
   mark 16 1 8,mark 17 1 18,mark 18 1 3,mark 19 1 19,
   mark 20 1 6,mark 21 1 11,mark 22 1 9,mark 23 1 25,
   mark 24 1 4,mark 25 1 20,mark 26 1 11,mark 27 1 19,
   mark 28 1 10,mark 29 1 33,mark 31 1 30,mark 32 1 16,
   mark 33 1 19,mark 34 1 15,mark 35 1 28,mark 36 1 6,
   mark 37 1 36,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 64 1 491,pin 225 5 1006]
private def layer9to9 : List Row :=
  []
private theorem part9to9 : Slice ChainPanel.latest 9 9 5 775 799 :=
  slices ChainPanel.latest (h:=2021) (ρ:=7) rows9to9 layer9to9 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,64]
    9 5 [1004,1005,1009] [9] [795,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 25 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] [25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,64] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows9to10 : List Row :=
  [mark 9 2 6,mark 10 2 3,mark 11 2 11,mark 12 2 2,
   mark 13 2 12,mark 14 2 5,mark 15 2 7,mark 16 2 8,
   mark 17 1 6,mark 17 2 12,mark 18 1 3,mark 19 1 19,
   mark 20 1 6,mark 21 1 11,mark 22 1 9,mark 23 1 25,
   mark 24 1 4,mark 25 1 20,mark 26 1 11,mark 27 1 19,
   mark 28 1 10,mark 29 1 33,mark 31 1 30,mark 32 1 16,
   mark 33 1 19,mark 34 1 15,mark 35 1 28,mark 54 1 494,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 34,pin 225 5 928]
private def layer9to10 : List Row :=
  []
private theorem part9to10 : Slice ChainPanel.latest 9 10 8 775 799 :=
  slices ChainPanel.latest (h:=2021) (ρ:=0) rows9to10 layer9to10 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,54,55,56,57,58,59,61]
    9 8 [1010] [9] [790,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 24 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [24,25,26,27,28,29,31,32,33,34,35,54,55,56,57,58,59,61] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band9 : FiniteCuts19227.Band 9 9 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part9to9 part9to10

end JSP233.OffsetWindow

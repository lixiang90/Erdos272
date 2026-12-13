module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows10to10 : List Row :=
  [mark 9 2 6,mark 10 2 3,mark 11 2 11,mark 12 2 2,
   mark 13 2 12,mark 14 2 5,mark 15 2 7,mark 16 2 8,
   mark 17 2 18,mark 18 1 1,mark 18 2 2,mark 19 1 19,
   mark 20 1 6,mark 21 1 11,mark 22 1 9,mark 23 1 25,
   mark 24 1 4,mark 25 1 20,mark 26 1 11,mark 27 1 19,
   mark 28 1 10,mark 29 1 33,mark 31 1 30,mark 32 1 16,
   mark 33 1 19,mark 34 1 15,mark 35 1 28,mark 54 1 494,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 32,pin 225 5 920]
private def layer10to10 : List Row :=
  []
private theorem part10to10 : Slice ChainPanel.latest 10 10 5 775 799 :=
  slices ChainPanel.latest (h:=2021) (ρ:=10) rows10to10 layer10to10 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,54,55,56,57,58,59,61]
    9 5 [1010,1090,1091,1095] [10] [788,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 24 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [24,25,26,27,28,29,31,32,33,34,35,54,55,56,57,58,59,61] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows10to11 : List Row :=
  [mark 10 2 3,mark 11 2 11,mark 12 2 2,mark 13 2 12,
   mark 14 2 5,mark 15 2 7,mark 16 2 8,mark 17 2 18,
   mark 18 2 3,mark 19 2 19,mark 20 2 6,mark 21 2 11,
   mark 22 2 9,mark 23 2 12,mark 48 1 241,pin 225 5 864]
private def layer10to11 : List Row :=
  [mark 23 1 12,mark 24 1 4,mark 25 1 20,mark 26 1 11,
   mark 27 1 19,mark 28 1 10,mark 29 1 33,mark 31 1 30,
   mark 32 1 16,mark 33 1 19,mark 34 1 15,mark 35 1 28,
   mark 54 1 254,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 25]
private theorem part10to11 : Slice ChainPanel.latest 10 11 9 775 799 :=
  slices ChainPanel.latest (h:=2021) (ρ:=13) rows10to11 layer10to11 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,48,54,55,56,57,58,59,61,62]
    10 9 [260] [10] [785,797,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 26 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] [26,27,28,29,31,32,33,34,35,48,54,55,56,57,58,59,61,62] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 785 [785] [797,799] <;> decide +kernel)

theorem band10 : FiniteCuts19227.Band 10 10 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part10to10 part10to11

end JSP233.OffsetWindow

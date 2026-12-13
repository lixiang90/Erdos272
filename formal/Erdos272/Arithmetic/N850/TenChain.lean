module

public import Erdos272.Certificates.N850.ChainTariff

@[expose] public section
namespace JSP233.ChainWindow
open ReachWindow (Slice slices combine splitCrowded)
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows10to10 : List Row :=
  [mark 19 1 2,mark 20 1 6,mark 21 1 11,mark 22 1 9,
   mark 23 1 25,mark 24 1 4,mark 25 1 20,mark 26 1 11,
   mark 27 1 19,mark 28 1 10,mark 29 1 33,mark 31 1 30,
   mark 32 1 16,mark 33 1 19,mark 34 1 15,mark 35 1 28,
   mark 36 1 6,mark 37 1 36,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 41 1 48,mark 60 1 543,mark 61 1 60,
   mark 9 2 6,mark 10 2 3,mark 11 2 11,mark 12 2 2,
   mark 13 2 12,mark 14 2 5,mark 15 2 7,mark 16 2 8,
   mark 17 2 18,mark 18 2 3,mark 19 2 17,pin 225 5 902]
private def layer10to10 : List Row :=
  []
private theorem part10to10 : Slice ChainPanel.latest 10 10 5 850 899 :=
  slices ChainPanel.latest (h:=2021) rows10to10 layer10to10 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,60,61]
    10 5 [1010,1108,1109,1113] [10] [869,891,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 25 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] [25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,60,61] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 869 [869] [891,899] <;> decide +kernel)

private def rows10to11 : List Row :=
  [mark 52 1 321,mark 10 2 3,mark 11 2 11,mark 12 2 2,
   mark 13 2 12,mark 14 2 5,mark 15 2 7,mark 16 2 8,
   mark 17 2 18,mark 18 2 3,mark 19 2 19,mark 20 2 6,
   mark 21 2 11,mark 22 2 9,mark 23 2 25,mark 24 2 4,
   mark 25 2 17,pin 225 5 830]
private def layer10to11 : List Row :=
  [mark 25 1 4,mark 26 1 11,mark 27 1 19,mark 28 1 10,
   mark 29 1 33,mark 31 1 30,mark 32 1 16,mark 33 1 19,
   mark 34 1 15,mark 35 1 28,mark 36 1 6,mark 37 1 36,
   mark 38 1 17,mark 39 1 26,mark 40 1 12,mark 41 1 7,
   mark 60 1 263,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 10]
private theorem part10to11 : Slice ChainPanel.latest 10 11 9 850 899 :=
  slices ChainPanel.latest (h:=2021) rows10to11 layer10to11 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,52,60,61,62,63,64]
    10 9 [327] [10] [865,883,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 27 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [27,28,29,31,32,33,34,35,36,37,38,39,40,41,52,60,61,62,63,64] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 865 [865] [883,899] <;> decide +kernel)

theorem band10 : FiniteCuts19227.Band 10 10 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part10to10 part10to11

end JSP233.ChainWindow

module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16to16 : List Row :=
  [mark 14 4 5,mark 15 4 7,mark 16 4 8,mark 17 4 18,
   mark 18 4 3,mark 19 3 19,mark 20 3 6,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 2 24,
   mark 29 3 9,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 1 43,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 4,mark 50 1 15,
   mark 51 1 32,mark 53 1 60,mark 54 1 9,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 62 1 29,
   mark 63 1 33,mark 66 1 5,mark 67 1 67,mark 68 1 30,
   mark 69 1 14,pin 225 5 354]
private def layer16to16 : List Row :=
  [mark 44 1 18,mark 49 1 42,mark 52 1 22,mark 55 1 42,
   mark 61 1 60,mark 64 1 32,mark 65 1 59]
private theorem part16to16 : Slice ChainPanel.latest 16 16 11 800 849 :=
  slices ChainPanel.latest (h:=1742) rows16to16 layer16to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    15 11 [596,1161,1306,1358] [11,14,16] [801,804,806,809,812,816,819,823,827,832,837,842,848,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 50 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 819 [801,804,806,809,812,816,819] [823,827,832,837,842,848,849] (by exact splitCrowded 806 [801,804,806] [809,812,816,819] (by apply splitCrowded 801 [801] [804,806] <;> decide +kernel) (by apply splitCrowded 812 [809,812] [816,819] <;> decide +kernel)) (by exact splitCrowded 832 [823,827,832] [837,842,848,849] (by apply splitCrowded 823 [823] [827,832] <;> decide +kernel) (by apply splitCrowded 842 [837,842] [848,849] <;> decide +kernel)))

private def rows16to17 : List Row :=
  [mark 15 4 7,mark 16 4 8,mark 17 4 18,mark 18 4 3,
   mark 19 4 19,mark 21 3 7,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 27 3 19,mark 32 2 16,mark 35 2 28,
   mark 37 2 36,mark 38 2 17,mark 40 2 12,mark 41 1 14,
   mark 43 1 36,mark 48 1 8,mark 54 1 9,mark 59 1 70,
   mark 62 1 29,mark 64 1 32,mark 67 1 29,pin 225 5 305]
private def layer16to17 : List Row :=
  [mark 20 3 5,mark 21 3 4,mark 25 3 20,mark 26 3 11,
   mark 28 3 10,mark 29 2 26,mark 29 3 8,mark 31 2 30,
   mark 33 2 19,mark 34 2 15,mark 36 2 6,mark 39 2 26,
   mark 41 2 33,mark 42 1 1,mark 43 1 8,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 61 1 60,mark 63 1 33,mark 65 1 59,mark 66 1 5]
private theorem part16to17 : Slice ChainPanel.latest 16 17 15 800 849 :=
  slices ChainPanel.latest (h:=1611) rows16to17 layer16to17 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    16 15 [228] [12,15,16] [801,804,807,810,813,816,820,824,828,833,838,843,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 50 [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 816 [801,804,807,810,813,816] [820,824,828,833,838,843,849] (by exact splitCrowded 807 [801,804,807] [810,813,816] (by apply splitCrowded 801 [801] [804,807] <;> decide +kernel) (by apply splitCrowded 810 [810] [813,816] <;> decide +kernel)) (by exact splitCrowded 828 [820,824,828] [833,838,843,849] (by apply splitCrowded 820 [820] [824,828] <;> decide +kernel) (by apply splitCrowded 838 [833,838] [843,849] <;> decide +kernel)))

theorem band16 : FiniteCuts19227.Band 16 16 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part16to16 part16to17

end JSP233.TransferWindow

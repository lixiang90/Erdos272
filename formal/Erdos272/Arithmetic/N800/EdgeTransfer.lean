module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17to17 : List Row :=
  [mark 15 4 7,mark 16 4 8,mark 17 4 18,mark 18 4 3,
   mark 19 4 19,mark 20 4 6,mark 21 4 11,mark 22 3 4,
   mark 22 4 4,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 33,
   mark 31 2 30,mark 32 2 16,mark 36 2 6,mark 39 2 26,
   mark 40 2 7,mark 41 2 48,mark 42 2 1,mark 44 1 18,
   mark 47 1 53,mark 48 1 8,mark 49 1 43,mark 50 1 15,
   mark 53 1 60,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 60,mark 63 1 33,mark 64 1 32,
   mark 66 1 5,mark 68 1 19,pin 225 5 296]
private def layer17to17 : List Row :=
  [mark 29 2 1,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 37 2 36,mark 38 2 17,mark 40 2 5,mark 43 1 25,
   mark 43 2 17,mark 45 1 21,mark 46 1 21,mark 49 1 4,
   mark 51 1 32,mark 52 1 22,mark 54 1 9,mark 55 1 42,
   mark 62 1 29,mark 65 1 59,mark 67 1 67]
private theorem part17to17 : Slice ChainPanel.latest 17 17 12 800 849 :=
  slices ChainPanel.latest (h:=1659) rows17to17 layer17to17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68]
    16 12 [498,968,1244,1322] [10,13,14,15,17] [801,803,805,808,811,814,817,820,824,828,832,837,842,847,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] (by decide +kernel) (by apply splitCells 49 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 817 [801,803,805,808,811,814,817] [820,824,828,832,837,842,847,849] (by exact splitCrowded 805 [801,803,805] [808,811,814,817] (by apply splitCrowded 801 [801] [803,805] <;> decide +kernel) (by apply splitCrowded 811 [808,811] [814,817] <;> decide +kernel)) (by exact splitCrowded 832 [820,824,828,832] [837,842,847,849] (by apply splitCrowded 824 [820,824] [828,832] <;> decide +kernel) (by apply splitCrowded 842 [837,842] [847,849] <;> decide +kernel)))

private def rows17to18 : List Row :=
  [mark 29 2 7,mark 29 3 11,mark 33 2 9,mark 51 1 32,
   mark 59 1 16,pin 225 5 265]
private def layer17to18 : List Row :=
  [mark 16 4 8,mark 17 4 18,mark 18 4 3,mark 19 4 19,
   mark 20 4 6,mark 21 4 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 14,mark 31 2 30,mark 32 2 16,
   mark 33 2 10,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 1 12,mark 41 2 37,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 54,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 1]
private theorem part17to18 : Slice ChainPanel.latest 17 18 16 800 849 :=
  slices ChainPanel.latest (h:=1538) rows17to18 layer17to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66]
    17 16 [48] [13,16,17] [801,804,807,810,813,816,820,824,828,832,837,842,848,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66] (by decide +kernel) (by apply splitCells 49 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 820 [801,804,807,810,813,816,820] [824,828,832,837,842,848,849] (by exact splitCrowded 807 [801,804,807] [810,813,816,820] (by decide +kernel) (by apply splitCrowded 813 [810,813] [816,820] <;> decide +kernel)) (by exact splitCrowded 832 [824,828,832] [837,842,848,849] (by decide +kernel) (by apply splitCrowded 842 [837,842] [848,849] <;> decide +kernel)))

theorem band17 : FiniteCuts19227.Band 17 17 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part17to17 part17to18

end JSP233.TransferWindow

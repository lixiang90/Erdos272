module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows15to15 : List Row :=
  [mark 13 3 11,mark 14 3 5,mark 15 3 7,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 2 6,mark 25 3 14,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 1 32,mark 41 2 16,mark 42 1 1,mark 45 1 21,
   mark 46 1 21,mark 47 1 35,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 59 1 70,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 32,mark 65 1 59,mark 68 1 30,mark 69 1 16,
   pin 225 5 424]
private def layer15to15 : List Row :=
  [mark 43 1 43,mark 44 1 18,mark 47 1 18,mark 58 1 27,
   mark 66 1 5,mark 67 1 67]
private theorem part15to15 : Slice ChainPanel.latest 15 15 10 800 849 :=
  slices ChainPanel.latest (h:=1814) rows15to15 layer15to15 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    14 10 [729,1209,1360,1363] [11,15] [803,807,812,817,822,828,835,842,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 50 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 817 [803,807,812,817] [822,828,835,842,849] (by apply splitCrowded 807 [803,807] [812,817] <;> decide +kernel) (by exact splitCrowded 828 [822,828] [835,842,849] (by decide +kernel) (by apply splitCrowded 835 [835] [842,849] <;> decide +kernel)))

private def rows15to16 : List Row :=
  [mark 20 3 6,mark 23 3 7,mark 28 2 10,mark 45 1 18,
   mark 46 1 21,mark 66 1 5,pin 225 5 390]
private def layer15to16 : List Row :=
  [mark 14 3 5,mark 15 3 7,mark 16 3 8,mark 17 3 18,
   mark 18 3 3,mark 19 3 19,mark 21 3 11,mark 22 3 9,
   mark 23 3 18,mark 24 3 4,mark 25 3 20,mark 26 2 4,
   mark 26 3 7,mark 27 2 19,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 1 44,mark 41 2 4,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 3,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 59,mark 67 1 57]
private theorem part15to16 : Slice ChainPanel.latest 15 16 14 800 849 :=
  slices ChainPanel.latest (h:=1724) rows15to16 layer15to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    15 14 [44] [13,15] [801,804,807,810,813,816,820,824,829,835,841,848,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 49 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 816 [801,804,807,810,813,816] [820,824,829,835,841,848,849] (by exact splitCrowded 807 [801,804,807] [810,813,816] (by apply splitCrowded 801 [801] [804,807] <;> decide +kernel) (by apply splitCrowded 810 [810] [813,816] <;> decide +kernel)) (by exact splitCrowded 829 [820,824,829] [835,841,848,849] (by apply splitCrowded 820 [820] [824,829] <;> decide +kernel) (by apply splitCrowded 841 [835,841] [848,849] <;> decide +kernel)))

theorem band15 : FiniteCuts19227.Band 15 15 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part15to15 part15to16

end JSP233.TransferWindow

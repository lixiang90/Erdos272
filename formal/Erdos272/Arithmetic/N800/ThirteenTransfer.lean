module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows13to13 : List Row :=
  [mark 12 3 2,mark 13 3 12,mark 14 3 5,mark 15 3 7,
   mark 16 3 8,mark 17 3 18,mark 18 3 3,mark 19 2 19,
   mark 20 2 6,mark 21 2 11,mark 22 2 9,mark 23 2 25,
   mark 24 2 4,mark 25 2 20,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 67,mark 68 1 30,mark 69 1 53,
   mark 70 1 2,pin 225 5 592]
private def layer13to13 : List Row :=
  []
private theorem part13to13 : Slice ChainPanel.latest 13 13 8 800 849 :=
  slices ChainPanel.latest (h:=2021) rows13to13 layer13to13 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70]
    12 8 [1010,1347,1408,1412] [13] [802,806,810,814,819,824,830,836,842,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70] (by decide +kernel) (by apply splitCells 50 [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 819 [802,806,810,814,819] [824,830,836,842,849] (by exact splitCrowded 806 [802,806] [810,814,819] (by decide +kernel) (by apply splitCrowded 810 [810] [814,819] <;> decide +kernel)) (by exact splitCrowded 830 [824,830] [836,842,849] (by decide +kernel) (by apply splitCrowded 836 [836] [842,849] <;> decide +kernel)))

private def rows13to14 : List Row :=
  [mark 13 3 11,mark 14 3 5,mark 15 3 7,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 2 25,mark 23 3 1,
   mark 24 2 4,mark 26 2 1,mark 27 2 19,mark 29 2 33,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 44 1 18,
   mark 47 1 53,mark 49 1 46,mark 53 1 60,mark 56 1 20,
   mark 57 1 2,mark 61 1 60,mark 66 1 5,mark 71 1 37,
   pin 225 5 546]
private def layer13to14 : List Row :=
  [mark 25 2 20,mark 26 2 10,mark 28 2 10,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 39 2 26,mark 40 2 11,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 45 1 21,mark 46 1 21,mark 48 1 8,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 54 1 9,
   mark 55 1 42,mark 57 1 34,mark 58 1 27,mark 59 1 70,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 67 1 67,mark 68 1 30,mark 69 1 53,mark 70 1 11]
private theorem part13to14 : Slice ChainPanel.latest 13 14 12 800 849 :=
  slices ChainPanel.latest (h:=2021) rows13to14 layer13to14 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71]
    13 12 [303] [12,13] [804,809,815,821,828,835,842,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71] (by decide +kernel) (by apply splitCells 51 [31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 821 [804,809,815,821] [828,835,842,849] (by apply splitCrowded 809 [804,809] [815,821] <;> decide +kernel) (by apply splitCrowded 835 [828,835] [842,849] <;> decide +kernel))

theorem band13 : FiniteCuts19227.Band 13 13 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part13to13 part13to14

end JSP233.TransferWindow

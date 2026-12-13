module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows24to24 : List Row :=
  [mark 22 5 9,mark 23 4 25,mark 24 4 4,mark 25 3 6,
   mark 25 4 2,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 20,mark 33 2 4,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 28,mark 40 1 1,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 40,pin 225 5 95]
private def layer24to24 : List Row :=
  [mark 25 3 12,mark 29 2 12,mark 31 2 30,mark 32 2 16,
   mark 33 2 16,mark 37 1 7,mark 38 1 17,mark 39 1 26,
   mark 40 1 12]
private theorem part24to24 : Slice ChainPanel.latest 24 24 19 800 849 :=
  slices ChainPanel.latest (h:=1000) rows24to24 layer24to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    23 19 [438,592,738,800] [12,17,20,24] [802,805,809,813,817,822,827,832,838,844,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 817 [802,805,809,813,817] [822,827,832,838,844,849] (by exact splitCrowded 805 [802,805] [809,813,817] (by decide +kernel) (by apply splitCrowded 809 [809] [813,817] <;> decide +kernel)) (by exact splitCrowded 832 [822,827,832] [838,844,849] (by apply splitCrowded 822 [822] [827,832] <;> decide +kernel) (by apply splitCrowded 838 [838] [844,849] <;> decide +kernel)))

private def rows24to25 : List Row :=
  [mark 23 6 4,mark 25 4 13,mark 29 3 14,mark 37 2 22,
   mark 38 2 7,mark 46 1 21,mark 47 1 46,mark 48 1 8,
   pin 225 5 80]
private def layer24to25 : List Row :=
  [mark 23 4 16,mark 23 5 4,mark 24 4 4,mark 25 4 8,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 19,
   mark 31 2 29,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 15,mark 38 1 10,
   mark 39 1 26,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 47 1 7,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 13]
private theorem part24to25 : Slice ChainPanel.latest 24 25 23 800 849 :=
  slices ChainPanel.latest (h:=1000) rows24to25 layer24to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    24 23 [80] [22,24] [802,806,810,814,819,824,829,835,841,848,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 46 [36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 819 [802,806,810,814,819] [824,829,835,841,848,849] (by decide +kernel) (by apply splitCrowded 835 [824,829,835] [841,848,849] <;> decide +kernel))

theorem band24 : FiniteCuts19227.Band 24 24 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part24to24 part24to25

end JSP233.TransferWindow

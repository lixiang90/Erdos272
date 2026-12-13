module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25to25 : List Row :=
  [mark 23 4 20,mark 23 5 1,mark 23 6 4,mark 24 4 4,
   mark 25 4 20,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 33,mark 31 2 26,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 1 10,mark 38 2 7,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 13,
   pin 225 5 80]
private def layer25to25 : List Row :=
  [mark 31 2 4]
private theorem part25to25 : Slice ChainPanel.latest 25 25 20 800 849 :=
  slices ChainPanel.latest (h:=1000) rows25to25 layer25to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    24 20 [500,662,750,800] [13,20,25] [802,806,810,814,819,824,830,836,842,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 46 [36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 819 [802,806,810,814,819] [824,830,836,842,849] (by apply splitCrowded 806 [802,806] [810,814,819] <;> decide +kernel) (by apply splitCrowded 830 [824,830] [836,842,849] <;> decide +kernel))

private def rows25to26 : List Row :=
  [mark 24 5 3,mark 25 5 9,mark 27 4 13,mark 31 3 23,
   mark 37 2 1,mark 38 2 17,mark 39 1 22,mark 39 2 4,
   mark 42 1 1,mark 47 1 9,mark 55 1 42,mark 56 1 20,
   pin 225 5 66]
private def layer25to26 : List Row :=
  [mark 25 4 10,mark 25 5 1,mark 26 4 11,mark 27 3 2,
   mark 27 4 5,mark 28 3 10,mark 29 3 33,mark 31 3 7,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 35,mark 40 1 12,mark 41 1 48,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 44,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 57 1 7]
private theorem part25to26 : Slice ChainPanel.latest 25 26 24 800 849 :=
  slices ChainPanel.latest (h:=1000) rows25to26 layer25to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    25 24 [96] [25] [804,810,816,822,829,837,845,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band25 : FiniteCuts19227.Band 25 25 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part25to25 part25to26

end JSP233.TransferWindow

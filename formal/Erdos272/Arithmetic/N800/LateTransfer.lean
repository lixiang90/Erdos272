module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23to23 : List Row :=
  [mark 22 4 9,mark 23 4 25,mark 24 4 4,mark 25 4 6,
   mark 29 3 6,mark 37 2 18,mark 42 1 1,mark 43 1 12,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 25,pin 225 5 110]
private def layer23to23 : List Row :=
  [mark 25 3 14,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 2 21,mark 29 3 5,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 1 11,mark 37 2 7,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 41 1 48,mark 43 1 32,mark 48 1 8]
private theorem part23to23 : Slice ChainPanel.latest 23 23 18 800 849 :=
  slices ChainPanel.latest (h:=1000) rows23to23 layer23to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55]
    22 18 [346,524,691,797] [12,16,18,19,20,23] [802,805,808,812,816,820,824,828,833,838,843,848,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 820 [802,805,808,812,816,820] [824,828,833,838,843,848,849] (by exact splitCrowded 808 [802,805,808] [812,816,820] (by exact splitCrowded 802 [802] [805,808] (by decide +kernel) (by apply splitCrowded 805 [805] [808] <;> decide +kernel)) (by exact splitCrowded 812 [812] [816,820] (by decide +kernel) (by apply splitCrowded 816 [816] [820] <;> decide +kernel))) (by exact splitCrowded 833 [824,828,833] [838,843,848,849] (by exact splitCrowded 824 [824] [828,833] (by decide +kernel) (by apply splitCrowded 828 [828] [833] <;> decide +kernel)) (by exact splitCrowded 843 [838,843] [848,849] (by apply splitCrowded 838 [838] [843] <;> decide +kernel) (by apply splitCrowded 848 [848] [849] <;> decide +kernel))))

private def rows23to24 : List Row :=
  [mark 22 7 2,mark 23 5 10,mark 25 4 1,mark 29 3 20,
   mark 37 2 26,mark 38 2 2,mark 49 1 46,mark 51 1 24,
   pin 225 5 93]
private def layer23to24 : List Row :=
  [mark 23 4 14,mark 24 4 4,mark 25 3 7,mark 25 4 12,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 2 3,
   mark 29 3 10,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 11,
   mark 38 1 14,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 50 1 15,
   mark 51 1 9,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 1]
private theorem part23to24 : Slice ChainPanel.latest 23 24 22 800 849 :=
  slices ChainPanel.latest (h:=1001) rows23to24 layer23to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    23 22 [77] [19,23] [804,809,814,819,825,831,838,845,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 46 [35,36,37,38,39,40,41,43,44,45] [46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 819 [804,809,814,819] [825,831,838,845,849] <;> decide +kernel)

theorem band23 : FiniteCuts19227.Band 23 23 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part23to23 part23to24

end JSP233.TransferWindow

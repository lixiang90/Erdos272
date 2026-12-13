module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows28to28 : List Row :=
  [mark 26 5 11,mark 27 4 4,mark 27 5 8,mark 27 6 7,
   mark 28 4 10,mark 29 3 21,mark 29 4 11,mark 31 3 30,
   mark 32 3 16,mark 33 2 8,mark 33 3 12,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 1 1,mark 40 2 11,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 5,pin 225 5 34]
private def layer28to28 : List Row :=
  []
private theorem part28to28 : Slice ChainPanel.latest 28 28 23 800 849 :=
  slices ChainPanel.latest (h:=1001) rows28to28 layer28to28 [17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    27 23 [500,667,750,800] [21,28] [803,809,816,823,831,840,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 39 [17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38] [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 816 [803,809,816] [823,831,840,849] <;> decide +kernel)

private def rows28to29 : List Row :=
  [mark 28 4 9,mark 29 4 1,mark 34 2 15,mark 36 2 1,
   pin 225 5 26]
private def layer28to29 : List Row :=
  [mark 27 5 15,mark 27 6 5,mark 28 5 2,mark 29 3 9,
   mark 29 4 23,mark 31 3 30,mark 32 3 16,mark 33 2 9,
   mark 33 3 10,mark 35 2 28,mark 36 2 5,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 1 41,
   mark 41 2 7,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 13]
private theorem part28to29 : Slice ChainPanel.latest 28 29 27 800 849 :=
  slices ChainPanel.latest (h:=1001) rows28to29 layer28to29 [17,19,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    28 27 [56] [28] [828,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 39 [17,19,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38] [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band28 : FiniteCuts19227.Band 28 28 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part28to28 part28to29

end JSP233.TransferWindow

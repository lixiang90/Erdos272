module

public import Erdos272.Certificates.N712.GapCoreBands

@[expose] public section
namespace JSP233.GapCoreWindow
open RowWindow (Row)
open RowWindow.Row
open GapCorePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21to21 : List Row :=
  [mark 20 4 8,mark 20 5 1,mark 21 4 16,mark 22 4 9,
   mark 23 4 2,mark 24 3 3,mark 25 3 20,mark 26 3 8,
   mark 31 2 11,mark 32 2 16,mark 33 2 19,mark 34 2 2,
   mark 37 1 9,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 24,pin 225 5 90]
private def layer21to21 : List Row :=
  [mark 23 3 19,mark 24 3 5,mark 26 2 3,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 30 1 4,mark 31 2 19,
   mark 33 1 3,mark 34 1 11,mark 35 1 34,mark 36 1 18,
   mark 37 1 13]
private theorem part21to21 : Slice FlankPanel.latest 21 21 16 712 723 :=
  slices FlankPanel.latest (h:=839) (ρ:=61) rows21to21 layer21to21 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    20 16 [335,474,605,670] [10,13,15,16,17,18,21] [712,715,718,721,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 715 [712,715] [718,721,723] (by apply splitCrowded 712 [712] [715] <;> decide +kernel) (by exact splitCrowded 718 [718] [721,723] (by decide +kernel) (by apply splitCrowded 721 [721] [723] <;> decide +kernel)))

private def rows21to22 : List Row :=
  [mark 21 6 7,mark 23 4 5,mark 25 3 8,mark 26 3 11,
   mark 31 2 6,mark 32 2 16,mark 33 2 6,pin 225 5 62]
private def layer21to22 : List Row :=
  [mark 21 4 5,mark 22 4 9,mark 23 3 18,mark 23 4 1,
   mark 24 1 3,mark 24 3 5,mark 25 3 13,mark 26 1 1,
   mark 27 2 18,mark 28 2 10,mark 29 2 33,mark 30 1 4,
   mark 31 2 24,mark 33 1 17,mark 34 1 12,mark 35 1 34,
   mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 15]
private theorem part21to22 : Slice FlankPanel.latest 21 22 20 712 723 :=
  slices FlankPanel.latest (h:=752) (ρ:=71) rows21to22 layer21to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    21 20 [80] [16,21] [712,718,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band21 : FiniteCuts19227.Band 21 21 712 723 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part21to21 part21to22

end JSP233.GapCoreWindow

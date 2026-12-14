module

public import Erdos272.Certificates.N712.GapCoreBands

@[expose] public section
namespace JSP233.GapCoreWindow
open RowWindow (Row)
open RowWindow.Row
open GapCorePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows15to15 : List Row :=
  [mark 14 3 7,mark 15 3 14,mark 16 3 6,mark 17 3 16,
   mark 18 3 8,mark 19 3 11,mark 20 3 9,mark 21 3 11,
   mark 22 3 9,mark 23 2 13,mark 23 3 12,mark 24 2 4,
   mark 25 2 20,mark 26 2 11,mark 27 2 19,mark 28 2 10,
   mark 29 1 5,mark 29 2 33,mark 30 1 4,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 1 12,mark 36 2 6,mark 37 1 20,mark 37 2 2,
   mark 38 1 16,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 52 1 16,mark 53 1 38,mark 54 1 24,
   mark 55 1 34,mark 56 1 28,mark 57 1 56,mark 58 1 16,
   pin 225 5 311]
private def layer15to15 : List Row :=
  [mark 35 1 6,mark 39 1 38,mark 48 1 20,mark 49 1 30,
   mark 50 1 24,mark 51 1 50,mark 52 1 3]
private theorem part15to15 : Slice FlankPanel.latest 15 15 10 712 723 :=
  slices FlankPanel.latest (h:=1380) (ρ:=27) rows15to15 layer15to15 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    14 10 [519,922,1035,1039] [10,12,13,15] [712,715,718,721,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide +kernel) (by apply splitCells 44 [30,31,32,33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 715 [712,715] [718,721,723] (by decide +kernel) (by apply splitCrowded 718 [718] [721,723] <;> decide +kernel))

private def rows15to16 : List Row :=
  [mark 22 3 9,mark 23 3 4,mark 26 1 7,mark 31 2 18,
   mark 41 1 5,pin 225 5 284]
private def layer15to16 : List Row :=
  [mark 15 3 14,mark 16 3 6,mark 17 3 16,mark 18 3 8,
   mark 19 3 11,mark 20 3 9,mark 21 3 10,mark 23 2 1,
   mark 23 3 20,mark 24 2 4,mark 25 2 20,mark 26 2 11,
   mark 27 2 19,mark 28 2 10,mark 29 2 33,mark 30 1 4,
   mark 31 2 12,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 1 6,mark 35 2 28,mark 36 1 12,mark 36 2 6,
   mark 37 1 21,mark 37 2 1,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 35,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 51 1 50,
   mark 52 1 18,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 56 1 28,mark 57 1 37]
private theorem part15to16 : Slice FlankPanel.latest 15 16 14 712 723 :=
  slices FlankPanel.latest (h:=1324) (ρ:=33) rows15to16 layer15to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    15 14 [52] [12,14,15] [712,714,716,719,722,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 44 [31,32,33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 716 [712,714,716] [719,722,723] (by apply splitCrowded 712 [712] [714,716] <;> decide +kernel) (by apply splitCrowded 719 [719] [722,723] <;> decide +kernel))

theorem band15 : FiniteCuts19227.Band 15 15 712 723 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part15to15 part15to16

end JSP233.GapCoreWindow

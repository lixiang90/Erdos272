module

public import Erdos272.Certificates.N712.GapCoreBands

@[expose] public section
namespace JSP233.GapCoreWindow
open RowWindow (Row)
open RowWindow.Row
open GapCorePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19to19 : List Row :=
  [mark 18 4 8,mark 19 4 11,mark 20 4 9,mark 21 3 3,
   mark 21 4 14,mark 22 3 8,mark 23 3 18,mark 24 3 12,
   mark 25 3 16,mark 26 3 12,mark 27 3 4,mark 29 2 30,
   mark 30 2 3,mark 31 2 23,mark 33 2 19,mark 34 2 15,
   mark 40 1 12,mark 41 1 30,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 47 1 40,mark 48 1 20,mark 50 1 24,
   pin 225 5 148]
private def layer19to19 : List Row :=
  [mark 21 3 2,mark 27 2 18,mark 28 2 10,mark 31 2 8,
   mark 32 2 16,mark 35 1 12,mark 35 2 22,mark 36 1 18,
   mark 37 1 22,mark 38 1 16,mark 39 1 38,mark 41 1 11,
   mark 45 1 44,mark 46 1 16,mark 49 1 30,mark 51 1 50,
   mark 52 1 5]
private theorem part19to19 : Slice FlankPanel.latest 19 19 14 712 723 :=
  slices FlankPanel.latest (h:=1025) (ρ:=44) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52]
    17 14 [251,398,695,818] [9,12,14,15,16,17,18,19] [712,714,715,716,718,720,722,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] (by decide +kernel) (by apply splitCells 42 [31,32,33,34,35,36,37,38,39,40,41] [42,43,44,45,46,47,48,49,50,51,52] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 716 [712,714,715,716] [718,720,722,723] (by exact splitCrowded 714 [712,714] [715,716] (by apply splitCrowded 712 [712] [714] <;> decide +kernel) (by apply splitCrowded 715 [715] [716] <;> decide +kernel)) (by exact splitCrowded 720 [718,720] [722,723] (by apply splitCrowded 718 [718] [720] <;> decide +kernel) (by apply splitCrowded 722 [722] [723] <;> decide +kernel)))

private def rows19to20 : List Row :=
  [mark 19 5 1,mark 21 4 1,mark 22 3 4,mark 22 4 5,
   mark 23 3 9,mark 32 2 16,pin 225 5 115]
private def layer19to20 : List Row :=
  [mark 19 4 9,mark 20 4 9,mark 21 4 13,mark 23 3 15,
   mark 24 1 3,mark 24 3 5,mark 25 3 20,mark 26 1 1,
   mark 26 3 11,mark 27 2 14,mark 27 3 5,mark 28 2 10,
   mark 29 2 33,mark 30 1 4,mark 31 2 30,mark 33 2 19,
   mark 34 2 15,mark 35 1 33,mark 35 2 1,mark 36 1 18,
   mark 37 1 22,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 25]
private theorem part19to20 : Slice FlankPanel.latest 19 20 18 712 723 :=
  slices FlankPanel.latest (h:=917) (ρ:=53) rows19to20 layer19to20 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]
    19 18 [61] [14,17,18,19] [712,716,720,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 716 [712,716] [720,723] <;> decide +kernel)

theorem band19 : FiniteCuts19227.Band 19 19 712 723 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.GapCoreWindow

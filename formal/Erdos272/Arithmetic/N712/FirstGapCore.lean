module

public import Erdos272.Certificates.N712.GapCoreBands

@[expose] public section
namespace JSP233.GapCoreWindow
open RowWindow (Row)
open RowWindow.Row
open GapCorePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18to18 : List Row :=
  [mark 17 4 15,mark 18 4 8,mark 19 4 11,mark 20 4 9,
   mark 21 3 10,mark 22 3 9,mark 23 3 22,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 8,mark 29 2 2,
   mark 30 1 4,mark 35 1 6,mark 39 1 38,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 48 1 20,mark 51 1 50,
   mark 52 1 15,mark 53 1 38,pin 225 5 180]
private def layer18to18 : List Row :=
  [mark 23 3 4,mark 24 1 4,mark 26 1 1,mark 27 2 11,
   mark 28 2 10,mark 29 2 32,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 1 12,
   mark 36 2 6,mark 37 1 13,mark 37 2 9,mark 38 1 16,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 47 1 40,mark 49 1 30,mark 50 1 24,mark 52 1 4,
   mark 54 1 24]
private theorem part18to18 : Slice FlankPanel.latest 18 18 13 712 723 :=
  slices FlankPanel.latest (h:=1131) (ρ:=43) rows18to18 layer18to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54]
    17 13 [302,580,847,901] [9,12,13,14,15,16,17,18] [712,713,714,715,716,717,718,720,721,722,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54] (by decide +kernel) (by apply splitCells 43 [31,32,33,34,35,36,37,38,39,40,41,42] [43,44,45,46,47,48,49,50,51,52,53,54] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 716 [712,713,714,715,716] [717,718,720,721,722,723] (by exact splitCrowded 713 [712,713] [714,715,716] (by apply splitCrowded 712 [712] [713] <;> decide +kernel) (by exact splitCrowded 714 [714] [715,716] (by decide +kernel) (by apply splitCrowded 715 [715] [716] <;> decide +kernel))) (by exact splitCrowded 720 [717,718,720] [721,722,723] (by exact splitCrowded 717 [717] [718,720] (by decide +kernel) (by apply splitCrowded 718 [718] [720] <;> decide +kernel)) (by exact splitCrowded 721 [721] [722,723] (by decide +kernel) (by apply splitCrowded 722 [722] [723] <;> decide +kernel))))

private def rows18to19 : List Row :=
  [mark 18 4 8,mark 26 3 6,mark 27 3 3,mark 34 2 15,
   mark 35 2 8,pin 225 5 147]
private def layer18to19 : List Row :=
  [mark 19 4 11,mark 20 4 9,mark 21 3 6,mark 21 4 14,
   mark 22 3 8,mark 23 3 18,mark 24 3 12,mark 25 3 16,
   mark 26 3 6,mark 27 2 19,mark 28 2 10,mark 29 2 30,
   mark 30 1 1,mark 30 2 3,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 35 1 13,mark 35 2 13,mark 36 1 18,
   mark 37 1 22,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 2]
private theorem part18to19 : Slice FlankPanel.latest 18 19 17 712 723 :=
  slices FlankPanel.latest (h:=1021) (ρ:=44) rows18to19 layer18to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52]
    18 17 [60] [13,16,17,18] [712,714,716,719,722,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] (by decide +kernel) (by apply splitCells 42 [31,32,33,34,35,36,37,38,39,40,41] [42,43,44,45,46,47,48,49,50,51,52] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 716 [712,714,716] [719,722,723] (by apply splitCrowded 712 [712] [714,716] <;> decide +kernel) (by apply splitCrowded 719 [719] [722,723] <;> decide +kernel))

theorem band18 : FiniteCuts19227.Band 18 18 712 723 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.GapCoreWindow

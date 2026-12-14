module

public import Erdos272.Certificates.N712.GapCoreBands

@[expose] public section
namespace JSP233.GapCoreWindow
open RowWindow (Row)
open RowWindow.Row
open GapCorePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16to16 : List Row :=
  [mark 15 3 3,mark 15 4 10,mark 16 3 6,mark 17 3 16,
   mark 18 3 8,mark 19 3 11,mark 20 3 9,mark 21 3 10,
   mark 22 3 9,mark 23 3 25,mark 24 2 2,mark 24 3 3,
   mark 25 2 20,mark 26 1 6,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 27,mark 36 1 18,
   mark 37 1 22,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 45 1 28,mark 46 1 16,
   mark 48 1 20,mark 51 1 50,mark 52 1 18,mark 53 1 38,
   mark 54 1 24,mark 56 1 20,pin 225 5 256]
private def layer16to16 : List Row :=
  [mark 30 1 4,mark 35 1 8,mark 43 1 22,mark 44 1 22,
   mark 45 1 16,mark 47 1 40,mark 49 1 30,mark 50 1 24,
   mark 55 1 34]
private theorem part16to16 : Slice FlankPanel.latest 16 16 11 712 723 :=
  slices FlankPanel.latest (h:=1251) (ρ:=33) rows16to16 layer16to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    15 11 [426,835,941,961] [10,12,13,14,15,16] [712,714,716,718,720,722,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 44 [31,32,33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 716 [712,714,716] [718,720,722,723] (by apply splitCrowded 712 [712] [714,716] <;> decide +kernel) (by apply splitCrowded 720 [718,720] [722,723] <;> decide +kernel))

private def rows16to17 : List Row :=
  [mark 16 4 6,mark 17 3 7,mark 17 4 8,mark 21 3 2,
   mark 22 3 9,mark 27 2 2,mark 34 2 15,mark 35 2 16,
   mark 37 1 22,mark 45 1 7,mark 55 1 2,pin 225 5 226]
private def layer16to17 : List Row :=
  [mark 18 3 8,mark 19 3 11,mark 20 3 9,mark 21 3 16,
   mark 23 3 20,mark 24 3 9,mark 25 2 18,mark 26 2 12,
   mark 27 2 18,mark 28 2 10,mark 29 2 33,mark 30 1 3,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 35 1 19,
   mark 36 1 18,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 37,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 18,
   mark 53 1 38,mark 54 1 24]
private theorem part16to17 : Slice FlankPanel.latest 16 17 15 712 723 :=
  slices FlankPanel.latest (h:=1170) (ρ:=34) rows16to17 layer16to17 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    16 15 [80] [12,15,16] [712,713,714,715,716,717,718,720,721,722,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 44 [32,33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 716 [712,713,714,715,716] [717,718,720,721,722,723] (by exact splitCrowded 713 [712,713] [714,715,716] (by decide +kernel) (by apply splitCrowded 714 [714] [715,716] <;> decide +kernel)) (by exact splitCrowded 720 [717,718,720] [721,722,723] (by apply splitCrowded 717 [717] [718,720] <;> decide +kernel) (by apply splitCrowded 721 [721] [722,723] <;> decide +kernel)))

theorem band16 : FiniteCuts19227.Band 16 16 712 723 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part16to16 part16to17

end JSP233.GapCoreWindow

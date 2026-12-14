module

public import Erdos272.Certificates.N712.GapCoreBands

@[expose] public section
namespace JSP233.GapCoreWindow
open RowWindow (Row)
open RowWindow.Row
open GapCorePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20to20 : List Row :=
  [mark 19 4 11,mark 20 4 9,mark 21 4 13,mark 22 3 2,
   mark 22 4 6,mark 23 3 24,mark 24 3 5,mark 25 3 20,
   mark 26 3 11,mark 27 3 10,mark 31 2 30,mark 33 2 5,
   mark 34 2 15,mark 35 2 11,mark 36 1 18,mark 40 1 12,
   mark 42 1 20,mark 44 1 22,mark 45 1 44,mark 47 1 12,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,pin 225 5 123]
private def layer20to20 : List Row :=
  [mark 24 1 2,mark 26 1 1,mark 27 2 9,mark 28 2 10,
   mark 29 2 33,mark 30 1 4,mark 32 2 16,mark 33 2 15,
   mark 35 1 23,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 41 1 40,mark 43 1 22,mark 46 1 16,mark 47 1 29]
private theorem part20to20 : Slice FlankPanel.latest 20 20 15 712 723 :=
  slices FlankPanel.latest (h:=954) (ρ:=53) rows20to20 layer20to20 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50]
    18 15 [263,387,631,767] [9,12,13,15,16,17,20] [712,714,716,719,721,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 716 [712,714,716] [719,721,723] (by exact splitCrowded 712 [712] [714,716] (by decide +kernel) (by apply splitCrowded 714 [714] [716] <;> decide +kernel)) (by exact splitCrowded 719 [719] [721,723] (by decide +kernel) (by apply splitCrowded 721 [721] [723] <;> decide +kernel)))

private def rows20to21 : List Row :=
  [mark 20 5 1,mark 22 4 9,mark 23 4 2,mark 25 3 3,
   mark 26 3 6,mark 32 2 12,mark 33 2 16,pin 225 5 87]
private def layer20to21 : List Row :=
  [mark 20 4 7,mark 21 4 16,mark 23 3 20,mark 24 3 8,
   mark 25 3 17,mark 26 1 1,mark 26 2 5,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 30 1 4,mark 31 2 30,
   mark 32 2 4,mark 33 1 6,mark 34 1 12,mark 35 1 34,
   mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 11]
private theorem part20to21 : Slice FlankPanel.latest 20 21 19 712 723 :=
  slices FlankPanel.latest (h:=823) (ρ:=61) rows20to21 layer20to21 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    20 19 [72] [15,19,20] [712,717,722,723]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 717 [712,717] [722,723] <;> decide +kernel)

theorem band20 : FiniteCuts19227.Band 20 20 712 723 :=
  combine FlankPanel.latest (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.GapCoreWindow

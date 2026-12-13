module

public import Erdos272.Certificates.N850.ChainTariff

@[expose] public section
namespace JSP233.ChainWindow
open ReachWindow (Slice slices combine splitCrowded)
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows14to14 : List Row :=
  [mark 41 1 4,mark 43 1 43,mark 45 1 21,mark 46 1 21,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 63 1 33,
   mark 65 1 59,mark 66 1 5,mark 69 1 22,mark 70 1 11,
   mark 71 1 44,mark 26 2 2,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 44,
   mark 12 3 2,mark 13 3 12,mark 14 3 5,mark 15 3 7,
   mark 16 3 8,mark 17 3 18,mark 18 3 3,mark 19 3 19,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 10,pin 225 5 458]
private def layer14to14 : List Row :=
  [mark 42 1 1,mark 44 1 18,mark 47 1 53,mark 55 1 42,
   mark 56 1 20,mark 62 1 29,mark 64 1 32,mark 67 1 67,
   mark 68 1 30,mark 69 1 32]
private theorem part14to14 : Slice ChainPanel.latest 14 14 9 850 899 :=
  slices ChainPanel.latest (h:=1940) rows14to14 layer14to14 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71]
    13 9 [646,1293,1455,1461] [12,14] [852,856,860,864,869,874,880,886,893,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71] (by decide +kernel) (by apply splitCells 51 [29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69,70,71] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 869 [852,856,860,864,869] [874,880,886,893,899] (by exact splitCrowded 856 [852,856] [860,864,869] (by decide +kernel) (by apply splitCrowded 860 [860] [864,869] <;> decide +kernel)) (by exact splitCrowded 880 [874,880] [886,893,899] (by decide +kernel) (by apply splitCrowded 886 [886] [893,899] <;> decide +kernel)))

private def rows14to15 : List Row :=
  [mark 57 1 33,mark 38 2 3,mark 40 2 12,pin 225 5 424]
private def layer14to15 : List Row :=
  [mark 41 1 32,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 2,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 67,mark 68 1 30,mark 69 1 18,
   mark 25 2 7,mark 26 2 11,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 15,mark 39 2 26,mark 41 2 16,mark 13 3 12,
   mark 14 3 5,mark 15 3 7,mark 16 3 8,mark 17 3 18,
   mark 18 3 3,mark 19 3 19,mark 20 3 6,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 14]
private theorem part14to15 : Slice ChainPanel.latest 14 15 13 850 899 :=
  slices ChainPanel.latest (h:=1816) rows14to15 layer14to15 [10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    14 13 [31] [13,14] [852,855,858,861,864,868,872,876,881,886,892,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 50 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 868 [852,855,858,861,864,868] [872,876,881,886,892,899] (by exact splitCrowded 858 [852,855,858] [861,864,868] (by apply splitCrowded 852 [852] [855,858] <;> decide +kernel) (by apply splitCrowded 861 [861] [864,868] <;> decide +kernel)) (by exact splitCrowded 881 [872,876,881] [886,892,899] (by apply splitCrowded 872 [872] [876,881] <;> decide +kernel) (by apply splitCrowded 886 [886] [892,899] <;> decide +kernel)))

theorem band14 : FiniteCuts19227.Band 14 14 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part14to14 part14to15

end JSP233.ChainWindow

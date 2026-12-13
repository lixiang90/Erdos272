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

private def rows17to17 : List Row :=
  [mark 40 1 4,mark 42 1 1,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 48 1 8,mark 49 1 33,mark 50 1 15,
   mark 52 1 22,mark 53 1 60,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 62 1 29,
   mark 64 1 3,mark 31 2 30,mark 32 2 16,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 40 2 4,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 9,mark 15 4 7,
   mark 16 4 8,mark 17 4 18,mark 18 4 3,mark 19 4 19,
   mark 20 4 6,pin 225 5 256]
private def layer17to17 : List Row :=
  [mark 41 1 48,mark 43 1 43,mark 47 1 53,mark 49 1 14,
   mark 51 1 32,mark 54 1 9,mark 61 1 60,mark 63 1 33,
   mark 28 2 1,mark 29 2 33,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 39 2 26,mark 40 2 5]
private theorem part17to17 : Slice ChainPanel.latest 17 17 12 850 899 :=
  slices ChainPanel.latest (h:=1440) rows17to17 layer17to17 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    16 12 [427,833,1080,1143] [10,13,14,15,17] [851,853,855,858,861,864,867,870,874,878,882,887,892,897,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 48 [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 867 [851,853,855,858,861,864,867] [870,874,878,882,887,892,897,899] (by exact splitCrowded 855 [851,853,855] [858,861,864,867] (by apply splitCrowded 851 [851] [853,855] <;> decide +kernel) (by apply splitCrowded 861 [858,861] [864,867] <;> decide +kernel)) (by exact splitCrowded 882 [870,874,878,882] [887,892,897,899] (by apply splitCrowded 874 [870,874] [878,882] <;> decide +kernel) (by apply splitCrowded 892 [887,892] [897,899] <;> decide +kernel)))

private def rows17to18 : List Row :=
  [mark 48 1 8,mark 52 1 22,mark 62 1 18,mark 37 2 17,
   mark 26 3 1,mark 28 3 10,pin 225 5 231]
private def layer17to18 : List Row :=
  [mark 39 1 3,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 29 2 30,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 19,
   mark 38 2 17,mark 39 2 24,mark 21 3 8,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 3 20,mark 26 3 10,
   mark 27 3 19,mark 29 3 3,mark 16 4 8,mark 17 4 18,
   mark 18 4 3,mark 19 4 19,mark 20 4 6,mark 21 4 3]
private theorem part17to18 : Slice ChainPanel.latest 17 18 16 850 899 :=
  slices ChainPanel.latest (h:=1368) rows17to18 layer17to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62]
    17 16 [47] [13,16,17] [852,855,858,861,864,868,872,876,880,884,889,894,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] (by decide +kernel) (by apply splitCells 47 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 868 [852,855,858,861,864,868] [872,876,880,884,889,894,899] (by apply splitCrowded 858 [852,855,858] [861,864,868] <;> decide +kernel) (by exact splitCrowded 880 [872,876,880] [884,889,894,899] (by decide +kernel) (by apply splitCrowded 889 [884,889] [894,899] <;> decide +kernel)))

theorem band17 : FiniteCuts19227.Band 17 17 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part17to17 part17to18

end JSP233.ChainWindow

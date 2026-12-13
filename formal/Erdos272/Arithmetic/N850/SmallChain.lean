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

private def rows15to15 : List Row :=
  [mark 38 1 1,mark 39 1 26,mark 40 1 12,mark 42 1 1,
   mark 43 1 43,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 51 1 32,mark 52 1 22,
   mark 53 1 24,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 63 1 33,
   mark 64 1 32,mark 23 2 1,mark 24 2 4,mark 25 2 20,
   mark 26 2 11,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 16,
   mark 13 3 12,mark 14 3 5,mark 15 3 7,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 3 24,pin 225 5 369]
private def layer15to15 : List Row :=
  [mark 41 1 48,mark 44 1 18,mark 50 1 15,mark 53 1 37,
   mark 54 1 9,mark 62 1 29,mark 65 1 12]
private theorem part15to15 : Slice ChainPanel.latest 15 15 10 850 899 :=
  slices ChainPanel.latest (h:=1594) rows15to15 layer15to15 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    14 10 [628,1062,1195,1198] [12,15] [851,854,857,860,864,868,872,876,881,886,892,898,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 48 [31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 868 [851,854,857,860,864,868] [872,876,881,886,892,898,899] (by exact splitCrowded 857 [851,854,857] [860,864,868] (by apply splitCrowded 851 [851] [854,857] <;> decide +kernel) (by apply splitCrowded 860 [860] [864,868] <;> decide +kernel)) (by exact splitCrowded 881 [872,876,881] [886,892,898,899] (by apply splitCrowded 872 [872] [876,881] <;> decide +kernel) (by apply splitCrowded 892 [886,892] [898,899] <;> decide +kernel)))

private def rows15to16 : List Row :=
  [mark 42 1 1,mark 46 1 21,mark 52 1 22,mark 27 2 4,
   mark 36 2 6,mark 23 3 9,mark 24 3 4,pin 225 5 342]
private def layer15to16 : List Row :=
  [mark 38 1 7,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 7,mark 25 2 9,
   mark 26 2 11,mark 27 2 15,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 37 2 36,mark 38 2 11,mark 14 3 5,
   mark 15 3 7,mark 16 3 8,mark 17 3 18,mark 18 3 3,
   mark 19 3 19,mark 20 3 6,mark 21 3 11,mark 22 3 9,
   mark 23 3 16,mark 25 3 11]
private theorem part15to16 : Slice ChainPanel.latest 15 16 14 850 899 :=
  slices ChainPanel.latest (h:=1530) rows15to16 layer15to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    15 14 [43] [13,15] [853,858,863,868,874,880,887,894,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 48 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 868 [853,858,863,868] [874,880,887,894,899] (by apply splitCrowded 858 [853,858] [863,868] <;> decide +kernel) (by exact splitCrowded 880 [874,880] [887,894,899] (by decide +kernel) (by apply splitCrowded 887 [887] [894,899] <;> decide +kernel)))

theorem band15 : FiniteCuts19227.Band 15 15 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part15to15 part15to16

end JSP233.ChainWindow

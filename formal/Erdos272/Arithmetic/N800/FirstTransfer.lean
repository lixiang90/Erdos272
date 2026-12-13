module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18to18 : List Row :=
  [mark 16 4 8,mark 17 4 18,mark 18 4 3,mark 19 4 19,
   mark 20 4 6,mark 21 3 5,mark 21 4 6,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 2 16,mark 29 3 11,
   mark 34 2 15,mark 36 2 6,mark 39 2 26,mark 40 2 12,
   mark 41 2 4,mark 44 1 18,mark 45 1 12,mark 46 1 21,
   mark 47 1 53,mark 52 1 22,mark 53 1 60,mark 55 1 42,
   mark 57 1 35,mark 58 1 27,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,pin 225 5 243]
private def layer18to18 : List Row :=
  [mark 29 2 6,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 35 2 28,mark 37 2 36,mark 38 2 17,mark 41 1 43,
   mark 42 1 1,mark 43 1 43,mark 45 1 10,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 54 1 9,
   mark 56 1 20,mark 59 1 70,mark 64 1 6]
private theorem part18to18 : Slice ChainPanel.latest 18 18 13 800 849 :=
  slices ChainPanel.latest (h:=1430) rows18to18 layer18to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    17 13 [412,801,1072,1144] [11,13,14,15,16,18] [800,802,804,806,808,810,812,815,818,821,824,828,832,836,840,845,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 48 [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 815 [800,802,804,806,808,810,812,815] [818,821,824,828,832,836,840,845,849] (by exact splitCrowded 806 [800,802,804,806] [808,810,812,815] (by exact splitCrowded 802 [800,802] [804,806] (by apply splitCrowded 800 [800] [802] <;> decide +kernel) (by apply splitCrowded 804 [804] [806] <;> decide +kernel)) (by exact splitCrowded 810 [808,810] [812,815] (by apply splitCrowded 808 [808] [810] <;> decide +kernel) (by apply splitCrowded 812 [812] [815] <;> decide +kernel))) (by exact splitCrowded 828 [818,821,824,828] [832,836,840,845,849] (by exact splitCrowded 821 [818,821] [824,828] (by apply splitCrowded 818 [818] [821] <;> decide +kernel) (by apply splitCrowded 824 [824] [828] <;> decide +kernel)) (by exact splitCrowded 836 [832,836] [840,845,849] (by apply splitCrowded 832 [832] [836] <;> decide +kernel) (by exact splitCrowded 840 [840] [845,849] (by decide +kernel) (by apply splitCrowded 845 [845] [849] <;> decide +kernel)))))

private def rows18to19 : List Row :=
  [mark 23 4 6,mark 27 3 8,mark 39 2 14,mark 48 1 8,
   mark 49 1 2,mark 50 1 15,pin 225 5 213]
private def layer18to19 : List Row :=
  [mark 18 4 2,mark 19 4 19,mark 20 4 6,mark 21 4 11,
   mark 22 4 9,mark 23 3 14,mark 23 4 4,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 12,mark 28 3 10,
   mark 29 2 9,mark 29 3 24,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 12,mark 40 1 3,
   mark 40 2 10,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 49 1 44,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 48]
private theorem part18to19 : Slice ChainPanel.latest 18 19 17 800 849 :=
  slices ChainPanel.latest (h:=1320) rows18to19 layer18to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    18 17 [45] [14,17,18] [801,804,806,809,812,815,818,822,826,830,834,839,844,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 46 [32,33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 818 [801,804,806,809,812,815,818] [822,826,830,834,839,844,849] (by exact splitCrowded 806 [801,804,806] [809,812,815,818] (by decide +kernel) (by apply splitCrowded 812 [809,812] [815,818] <;> decide +kernel)) (by exact splitCrowded 830 [822,826,830] [834,839,844,849] (by decide +kernel) (by apply splitCrowded 839 [834,839] [844,849] <;> decide +kernel)))

theorem band18 : FiniteCuts19227.Band 18 18 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.TransferWindow

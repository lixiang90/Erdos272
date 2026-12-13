module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19to19 : List Row :=
  [mark 18 4 2,mark 19 4 19,mark 20 4 6,mark 21 4 11,
   mark 22 4 9,mark 23 3 18,mark 23 4 7,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 15,mark 32 2 11,mark 34 2 15,mark 40 1 12,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 50 1 4,mark 51 1 32,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 57 1 35,mark 58 1 27,pin 225 5 199]
private def layer19to19 : List Row :=
  [mark 29 2 18,mark 31 2 30,mark 32 2 6,mark 33 2 19,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 1 10,mark 39 2 15,mark 41 1 48,mark 42 1 1,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 12,
   mark 52 1 22,mark 56 1 20,mark 59 1 63]
private theorem part19to19 : Slice ChainPanel.latest 19 19 14 800 849 :=
  slices ChainPanel.latest (h:=1251) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    18 14 [342,659,938,997] [11,14,15,16,17,18,19] [800,801,802,804,806,808,810,812,814,816,818,820,823,826,829,832,836,840,844,848,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 46 [32,33,34,35,36,37,38,39,40,41,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 816 [800,801,802,804,806,808,810,812,814,816] [818,820,823,826,829,832,836,840,844,848,849] (by exact splitCrowded 806 [800,801,802,804,806] [808,810,812,814,816] (by exact splitCrowded 801 [800,801] [802,804,806] (by apply splitCrowded 800 [800] [801] <;> decide +kernel) (by exact splitCrowded 802 [802] [804,806] (by decide +kernel) (by apply splitCrowded 804 [804] [806] <;> decide +kernel))) (by exact splitCrowded 810 [808,810] [812,814,816] (by apply splitCrowded 808 [808] [810] <;> decide +kernel) (by exact splitCrowded 812 [812] [814,816] (by decide +kernel) (by apply splitCrowded 814 [814] [816] <;> decide +kernel)))) (by exact splitCrowded 829 [818,820,823,826,829] [832,836,840,844,848,849] (by exact splitCrowded 820 [818,820] [823,826,829] (by apply splitCrowded 818 [818] [820] <;> decide +kernel) (by exact splitCrowded 823 [823] [826,829] (by decide +kernel) (by apply splitCrowded 826 [826] [829] <;> decide +kernel))) (by exact splitCrowded 840 [832,836,840] [844,848,849] (by exact splitCrowded 832 [832] [836,840] (by decide +kernel) (by apply splitCrowded 836 [836] [840] <;> decide +kernel)) (by exact splitCrowded 844 [844] [848,849] (by decide +kernel) (by apply splitCrowded 848 [848] [849] <;> decide +kernel)))))

private def rows19to20 : List Row :=
  [mark 23 4 4,mark 29 3 6,mark 34 2 3,mark 51 1 32,
   mark 59 1 7,pin 225 5 176]
private def layer19to20 : List Row :=
  [mark 19 4 18,mark 20 4 6,mark 21 4 11,mark 22 4 9,
   mark 23 3 17,mark 23 4 4,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 2 25,
   mark 29 3 3,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 12,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 1 13,mark 38 2 4,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 7]
private theorem part19to20 : Slice ChainPanel.latest 19 20 18 800 849 :=
  slices ChainPanel.latest (h:=1179) rows19to20 layer19to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    19 18 [43] [14,17,18,19] [801,804,807,810,813,816,819,823,827,831,835,840,845,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 46 [33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 819 [801,804,807,810,813,816,819] [823,827,831,835,840,845,849] (by exact splitCrowded 807 [801,804,807] [810,813,816,819] (by apply splitCrowded 801 [801] [804,807] <;> decide +kernel) (by apply splitCrowded 813 [810,813] [816,819] <;> decide +kernel)) (by exact splitCrowded 831 [823,827,831] [835,840,845,849] (by apply splitCrowded 823 [823] [827,831] <;> decide +kernel) (by apply splitCrowded 840 [835,840] [845,849] <;> decide +kernel)))

theorem band19 : FiniteCuts19227.Band 19 19 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.TransferWindow

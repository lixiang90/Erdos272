module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20to20 : List Row :=
  [mark 19 4 19,mark 20 4 6,mark 21 4 11,mark 22 4 9,
   mark 23 3 18,mark 23 4 6,mark 24 3 4,mark 25 3 14,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 5,
   mark 37 1 4,mark 38 1 17,mark 41 1 48,mark 43 1 26,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 50 1 15,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 57 1 35,
   mark 58 1 18,pin 225 5 170]
private def layer20to20 : List Row :=
  [mark 25 3 7,mark 29 2 28,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 31,mark 39 1 26,mark 40 1 12,mark 42 1 1,
   mark 43 1 18,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 51 1 32,mark 55 1 42,mark 56 1 20]
private theorem part20to20 : Slice ChainPanel.latest 20 20 15 800 849 :=
  slices ChainPanel.latest (h:=1150) rows20to20 layer20to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    19 15 [317,593,855,920] [11,14,15,16,17,18,20] [800,801,802,803,804,805,806,807,808,810,812,814,816,818,820,822,824,826,828,831,834,837,840,843,846,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide +kernel) (by apply splitCells 46 [33,34,35,36,37,38,39,40,41,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 816 [800,801,802,803,804,805,806,807,808,810,812,814,816] [818,820,822,824,826,828,831,834,837,840,843,846,849] (by exact splitCrowded 805 [800,801,802,803,804,805] [806,807,808,810,812,814,816] (by exact splitCrowded 802 [800,801,802] [803,804,805] (by exact splitCrowded 800 [800] [801,802] (by decide +kernel) (by apply splitCrowded 801 [801] [802] <;> decide +kernel)) (by exact splitCrowded 803 [803] [804,805] (by decide +kernel) (by apply splitCrowded 804 [804] [805] <;> decide +kernel))) (by exact splitCrowded 808 [806,807,808] [810,812,814,816] (by exact splitCrowded 806 [806] [807,808] (by decide +kernel) (by apply splitCrowded 807 [807] [808] <;> decide +kernel)) (by exact splitCrowded 812 [810,812] [814,816] (by apply splitCrowded 810 [810] [812] <;> decide +kernel) (by apply splitCrowded 814 [814] [816] <;> decide +kernel)))) (by exact splitCrowded 828 [818,820,822,824,826,828] [831,834,837,840,843,846,849] (by exact splitCrowded 822 [818,820,822] [824,826,828] (by exact splitCrowded 818 [818] [820,822] (by decide +kernel) (by apply splitCrowded 820 [820] [822] <;> decide +kernel)) (by exact splitCrowded 824 [824] [826,828] (by decide +kernel) (by apply splitCrowded 826 [826] [828] <;> decide +kernel))) (by exact splitCrowded 837 [831,834,837] [840,843,846,849] (by exact splitCrowded 831 [831] [834,837] (by decide +kernel) (by apply splitCrowded 834 [834] [837] <;> decide +kernel)) (by exact splitCrowded 843 [840,843] [846,849] (by apply splitCrowded 840 [840] [843] <;> decide +kernel) (by apply splitCrowded 846 [846] [849] <;> decide +kernel)))))

private def rows20to21 : List Row :=
  [mark 20 5 3,mark 23 4 6,mark 35 2 24,mark 39 1 3,
   mark 48 1 8,mark 50 1 15,mark 54 1 9,pin 225 5 142]
private def layer20to21 : List Row :=
  [mark 20 4 2,mark 21 4 11,mark 22 4 9,mark 23 3 3,
   mark 23 4 17,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 2 29,mark 29 3 4,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 4,mark 36 2 6,mark 37 1 6,mark 37 2 30,
   mark 38 1 17,mark 39 1 23,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 49 1 46,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 55 1 42,mark 56 1 11]
private theorem part20to21 : Slice ChainPanel.latest 20 21 19 800 849 :=
  slices ChainPanel.latest (h:=1060) rows20to21 layer20to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    20 19 [56] [15,18,19,20] [802,805,809,813,817,821,825,830,835,840,845,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 821 [802,805,809,813,817,821] [825,830,835,840,845,849] (by exact splitCrowded 809 [802,805,809] [813,817,821] (by apply splitCrowded 802 [802] [805,809] <;> decide +kernel) (by apply splitCrowded 813 [813] [817,821] <;> decide +kernel)) (by exact splitCrowded 835 [825,830,835] [840,845,849] (by apply splitCrowded 825 [825] [830,835] <;> decide +kernel) (by apply splitCrowded 840 [840] [845,849] <;> decide +kernel)))

theorem band20 : FiniteCuts19227.Band 20 20 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.TransferWindow

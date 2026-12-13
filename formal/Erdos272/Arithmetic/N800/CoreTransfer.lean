module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21to21 : List Row :=
  [mark 20 4 2,mark 20 5 4,mark 21 4 11,mark 22 4 9,
   mark 23 4 22,mark 27 3 15,mark 28 3 10,mark 29 3 3,
   mark 37 1 8,mark 40 1 9,mark 44 1 18,mark 45 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 54 1 9,mark 55 1 42,
   pin 225 5 140]
private def layer21to21 : List Row :=
  [mark 23 3 2,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 5,mark 29 2 30,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 28,mark 38 1 17,mark 39 1 26,mark 40 1 3,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 46 1 21,
   mark 53 1 60,mark 56 1 5]
private theorem part21to21 : Slice ChainPanel.latest 21 21 16 800 849 :=
  slices ChainPanel.latest (h:=1052) rows21to21 layer21to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    20 16 [302,529,747,841] [11,14,16,17,18,19,21] [800,801,802,803,804,805,806,807,808,810,812,814,816,818,820,822,824,826,828,831,834,837,840,843,846,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 816 [800,801,802,803,804,805,806,807,808,810,812,814,816] [818,820,822,824,826,828,831,834,837,840,843,846,849] (by exact splitCrowded 805 [800,801,802,803,804,805] [806,807,808,810,812,814,816] (by exact splitCrowded 802 [800,801,802] [803,804,805] (by exact splitCrowded 800 [800] [801,802] (by decide +kernel) (by apply splitCrowded 801 [801] [802] <;> decide +kernel)) (by exact splitCrowded 803 [803] [804,805] (by decide +kernel) (by apply splitCrowded 804 [804] [805] <;> decide +kernel))) (by exact splitCrowded 808 [806,807,808] [810,812,814,816] (by exact splitCrowded 806 [806] [807,808] (by decide +kernel) (by apply splitCrowded 807 [807] [808] <;> decide +kernel)) (by exact splitCrowded 812 [810,812] [814,816] (by apply splitCrowded 810 [810] [812] <;> decide +kernel) (by apply splitCrowded 814 [814] [816] <;> decide +kernel)))) (by exact splitCrowded 828 [818,820,822,824,826,828] [831,834,837,840,843,846,849] (by exact splitCrowded 822 [818,820,822] [824,826,828] (by exact splitCrowded 818 [818] [820,822] (by decide +kernel) (by apply splitCrowded 820 [820] [822] <;> decide +kernel)) (by exact splitCrowded 824 [824] [826,828] (by decide +kernel) (by apply splitCrowded 826 [826] [828] <;> decide +kernel))) (by exact splitCrowded 837 [831,834,837] [840,843,846,849] (by exact splitCrowded 831 [831] [834,837] (by decide +kernel) (by apply splitCrowded 834 [834] [837] <;> decide +kernel)) (by exact splitCrowded 843 [840,843] [846,849] (by apply splitCrowded 840 [840] [843] <;> decide +kernel) (by apply splitCrowded 846 [846] [849] <;> decide +kernel)))))

private def rows21to22 : List Row :=
  [mark 21 5 6,mark 21 6 3,mark 28 3 8,mark 29 3 13,
   mark 35 2 17,mark 44 1 8,mark 46 1 21,mark 50 1 15,
   mark 52 1 22,pin 225 5 116]
private def layer21to22 : List Row :=
  [mark 21 4 2,mark 22 4 9,mark 23 3 4,mark 23 4 21,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 2,mark 29 2 20,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 11,mark 36 2 6,
   mark 37 1 23,mark 37 2 13,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 10,mark 45 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 51 1 32,mark 53 1 60,mark 54 1 9,
   mark 55 1 19]
private theorem part21to22 : Slice ChainPanel.latest 21 22 20 800 849 :=
  slices ChainPanel.latest (h:=1000) rows21to22 layer21to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    21 20 [72] [16,20,21] [802,806,810,814,818,822,827,832,837,842,847,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 822 [802,806,810,814,818,822] [827,832,837,842,847,849] (by apply splitCrowded 810 [802,806,810] [814,818,822] <;> decide +kernel) (by apply splitCrowded 837 [827,832,837] [842,847,849] <;> decide +kernel))

theorem band21 : FiniteCuts19227.Band 21 21 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part21to21 part21to22

end JSP233.TransferWindow

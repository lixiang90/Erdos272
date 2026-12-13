module

public import Erdos272.Certificates.N800.TransferBands

@[expose] public section
namespace JSP233.TransferWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22to22 : List Row :=
  [mark 21 4 5,mark 21 5 6,mark 22 4 9,mark 23 4 18,
   mark 27 3 16,mark 28 3 10,mark 29 3 9,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 44 1 18,mark 45 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 53 1 44,mark 54 1 9,mark 55 1 16,
   pin 225 5 120]
private def layer22to22 : List Row :=
  [mark 23 3 7,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 3,mark 29 2 24,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 1 25,mark 37 2 10,mark 38 1 17,mark 39 1 26,
   mark 43 1 43,mark 46 1 21,mark 52 1 22,mark 53 1 17]
private theorem part22to22 : Slice ChainPanel.latest 22 22 17 800 849 :=
  slices ChainPanel.latest (h:=1001) rows22to22 layer22to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55]
    21 17 [329,519,705,800] [11,15,17,18,19,22] [801,803,805,807,810,812,815,818,821,824,827,830,833,837,840,844,848,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 821 [801,803,805,807,810,812,815,818,821] [824,827,830,833,837,840,844,848,849] (by exact splitCrowded 807 [801,803,805,807] [810,812,815,818,821] (by exact splitCrowded 803 [801,803] [805,807] (by apply splitCrowded 801 [801] [803] <;> decide +kernel) (by apply splitCrowded 805 [805] [807] <;> decide +kernel)) (by exact splitCrowded 812 [810,812] [815,818,821] (by apply splitCrowded 810 [810] [812] <;> decide +kernel) (by exact splitCrowded 815 [815] [818,821] (by decide +kernel) (by apply splitCrowded 818 [818] [821] <;> decide +kernel)))) (by exact splitCrowded 833 [824,827,830,833] [837,840,844,848,849] (by exact splitCrowded 827 [824,827] [830,833] (by apply splitCrowded 824 [824] [827] <;> decide +kernel) (by apply splitCrowded 830 [830] [833] <;> decide +kernel)) (by exact splitCrowded 840 [837,840] [844,848,849] (by apply splitCrowded 837 [837] [840] <;> decide +kernel) (by exact splitCrowded 844 [844] [848,849] (by decide +kernel) (by apply splitCrowded 848 [848] [849] <;> decide +kernel)))))

private def rows22to23 : List Row :=
  [mark 22 6 3,mark 23 4 3,mark 24 4 4,mark 25 4 10,
   mark 29 3 8,mark 36 2 6,mark 37 2 28,mark 43 1 42,
   mark 44 1 18,mark 48 1 8,pin 225 5 107]
private def layer22to23 : List Row :=
  [mark 22 4 5,mark 23 4 23,mark 25 3 8,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 2 18,mark 29 3 8,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 1,mark 37 1 7,mark 38 1 17,
   mark 39 1 26,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 2,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 29]
private theorem part22to23 : Slice ChainPanel.latest 22 23 21 800 849 :=
  slices ChainPanel.latest (h:=1001) rows22to23 layer22to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55]
    22 21 [80] [17,22] [804,809,814,819,825,831,837,844,849]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 819 [804,809,814,819] [825,831,837,844,849] <;> decide +kernel)

theorem band22 : FiniteCuts19227.Band 22 22 800 849 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.TransferWindow

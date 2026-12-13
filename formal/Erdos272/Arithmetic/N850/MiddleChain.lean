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

private def rows20to20 : List Row :=
  [mark 37 1 19,mark 38 1 17,mark 41 1 48,mark 43 1 43,
   mark 46 1 12,mark 47 1 53,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 54 1 9,mark 56 1 20,mark 23 3 14,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 7,mark 18 4 3,mark 19 4 19,mark 20 4 6,
   mark 21 4 11,mark 22 4 9,mark 23 4 1,pin 225 5 163]
private def layer20to20 : List Row :=
  [mark 39 1 26,mark 40 1 12,mark 42 1 1,mark 44 1 18,
   mark 45 1 21,mark 46 1 10,mark 48 1 8,mark 52 1 22,
   mark 53 1 60,mark 55 1 42,mark 57 1 24,mark 28 2 4,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 17,
   mark 23 3 11]
private theorem part20to20 : Slice ChainPanel.latest 20 20 15 850 899 :=
  slices ChainPanel.latest (h:=1114) rows20to20 layer20to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    19 15 [311,573,824,891] [11,14,15,16,17,18,20] [850,851,852,853,855,856,858,860,862,864,866,868,870,872,875,878,881,884,887,890,894,898,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 46 [33,34,35,36,37,38,39,40,41,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 866 [850,851,852,853,855,856,858,860,862,864,866] [868,870,872,875,878,881,884,887,890,894,898,899] (by exact splitCrowded 855 [850,851,852,853,855] [856,858,860,862,864,866] (by exact splitCrowded 851 [850,851] [852,853,855] (by apply splitCrowded 850 [850] [851] <;> decide +kernel) (by exact splitCrowded 852 [852] [853,855] (by decide +kernel) (by apply splitCrowded 853 [853] [855] <;> decide +kernel))) (by exact splitCrowded 860 [856,858,860] [862,864,866] (by exact splitCrowded 856 [856] [858,860] (by decide +kernel) (by apply splitCrowded 858 [858] [860] <;> decide +kernel)) (by exact splitCrowded 862 [862] [864,866] (by decide +kernel) (by apply splitCrowded 864 [864] [866] <;> decide +kernel)))) (by exact splitCrowded 881 [868,870,872,875,878,881] [884,887,890,894,898,899] (by exact splitCrowded 872 [868,870,872] [875,878,881] (by exact splitCrowded 868 [868] [870,872] (by decide +kernel) (by apply splitCrowded 870 [870] [872] <;> decide +kernel)) (by exact splitCrowded 875 [875] [878,881] (by decide +kernel) (by apply splitCrowded 878 [878] [881] <;> decide +kernel))) (by exact splitCrowded 890 [884,887,890] [894,898,899] (by exact splitCrowded 884 [884] [887,890] (by decide +kernel) (by apply splitCrowded 887 [887] [890] <;> decide +kernel)) (by exact splitCrowded 894 [894] [898,899] (by decide +kernel) (by apply splitCrowded 898 [898] [899] <;> decide +kernel)))))

private def rows20to21 : List Row :=
  [mark 53 1 35,mark 34 2 15,mark 35 2 3,mark 36 2 6,
   mark 23 4 6,mark 20 5 4,pin 225 5 137]
private def layer20to21 : List Row :=
  [mark 37 1 13,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 25,mark 54 1 9,mark 55 1 34,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 35 2 25,
   mark 37 2 23,mark 23 3 4,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 1,
   mark 20 4 3,mark 21 4 11,mark 22 4 9,mark 23 4 16]
private theorem part20to21 : Slice ChainPanel.latest 20 21 19 850 899 :=
  slices ChainPanel.latest (h:=1036) rows20to21 layer20to21 [13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    20 19 [51] [15,18,19,20] [852,856,860,864,868,872,877,882,887,892,898,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 872 [852,856,860,864,868,872] [877,882,887,892,898,899] (by exact splitCrowded 860 [852,856,860] [864,868,872] (by apply splitCrowded 852 [852] [856,860] <;> decide +kernel) (by apply splitCrowded 864 [864] [868,872] <;> decide +kernel)) (by exact splitCrowded 887 [877,882,887] [892,898,899] (by apply splitCrowded 877 [877] [882,887] <;> decide +kernel) (by apply splitCrowded 892 [892] [898,899] <;> decide +kernel)))

theorem band20 : FiniteCuts19227.Band 20 20 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.ChainWindow

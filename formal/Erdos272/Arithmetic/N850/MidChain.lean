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

private def rows19to19 : List Row :=
  [mark 39 1 26,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 46 1 21,mark 47 1 53,mark 49 1 46,mark 52 1 22,
   mark 54 1 9,mark 56 1 16,mark 57 1 35,mark 34 2 11,
   mark 21 3 6,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 18,mark 17 4 18,
   mark 18 4 3,mark 19 4 19,mark 20 4 6,mark 21 4 6,
   pin 225 5 187]
private def layer19to19 : List Row :=
  [mark 37 1 4,mark 38 1 17,mark 40 1 12,mark 44 1 18,
   mark 45 1 21,mark 48 1 8,mark 50 1 15,mark 51 1 32,
   mark 53 1 60,mark 55 1 42,mark 56 1 4,mark 58 1 27,
   mark 59 1 17,mark 27 2 1,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 4,
   mark 35 2 28,mark 36 2 6,mark 37 2 33]
private theorem part19to19 : Slice ChainPanel.latest 19 19 14 850 899 :=
  slices ChainPanel.latest (h:=1193) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    18 14 [318,614,894,951] [11,14,15,16,17,18,19] [850,852,854,856,858,860,862,864,867,870,873,876,880,884,888,892,896,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 46 [32,33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 867 [850,852,854,856,858,860,862,864,867] [870,873,876,880,884,888,892,896,899] (by exact splitCrowded 856 [850,852,854,856] [858,860,862,864,867] (by exact splitCrowded 852 [850,852] [854,856] (by apply splitCrowded 850 [850] [852] <;> decide +kernel) (by apply splitCrowded 854 [854] [856] <;> decide +kernel)) (by exact splitCrowded 860 [858,860] [862,864,867] (by apply splitCrowded 858 [858] [860] <;> decide +kernel) (by exact splitCrowded 862 [862] [864,867] (by decide +kernel) (by apply splitCrowded 864 [864] [867] <;> decide +kernel)))) (by exact splitCrowded 880 [870,873,876,880] [884,888,892,896,899] (by exact splitCrowded 873 [870,873] [876,880] (by apply splitCrowded 870 [870] [873] <;> decide +kernel) (by apply splitCrowded 876 [876] [880] <;> decide +kernel)) (by exact splitCrowded 888 [884,888] [892,896,899] (by apply splitCrowded 884 [884] [888] <;> decide +kernel) (by exact splitCrowded 892 [892] [896,899] (by decide +kernel) (by apply splitCrowded 896 [896] [899] <;> decide +kernel)))))

private def rows19to20 : List Row :=
  [mark 51 1 1,mark 54 1 9,mark 57 1 29,mark 35 2 3,
   mark 28 3 5,mark 29 3 1,mark 23 4 4,pin 225 5 164]
private def layer19to20 : List Row :=
  [mark 37 1 14,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 31,mark 52 1 22,
   mark 53 1 60,mark 55 1 42,mark 56 1 20,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 25,mark 36 2 6,mark 37 2 22,mark 23 3 21,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 5,mark 19 4 19,mark 20 4 6,mark 21 4 11,
   mark 22 4 9,mark 23 4 1]
private theorem part19to20 : Slice ChainPanel.latest 19 20 18 850 899 :=
  slices ChainPanel.latest (h:=1120) rows19to20 layer19to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    19 18 [42] [14,17,18,19] [852,855,858,861,864,868,872,876,880,884,889,894,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 45 [33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 868 [852,855,858,861,864,868] [872,876,880,884,889,894,899] (by exact splitCrowded 858 [852,855,858] [861,864,868] (by apply splitCrowded 852 [852] [855,858] <;> decide +kernel) (by apply splitCrowded 861 [861] [864,868] <;> decide +kernel)) (by exact splitCrowded 880 [872,876,880] [884,889,894,899] (by apply splitCrowded 872 [872] [876,880] <;> decide +kernel) (by apply splitCrowded 889 [884,889] [894,899] <;> decide +kernel)))

theorem band19 : FiniteCuts19227.Band 19 19 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.ChainWindow

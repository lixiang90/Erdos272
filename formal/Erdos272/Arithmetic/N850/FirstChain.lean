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

private def rows18to18 : List Row :=
  [mark 40 1 12,mark 42 1 1,mark 44 1 18,mark 46 1 21,
   mark 47 1 53,mark 50 1 15,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 59 1 69,
   mark 61 1 24,mark 29 2 6,mark 31 2 30,mark 32 2 16,
   mark 20 3 1,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 4,mark 16 4 8,mark 17 4 18,mark 18 4 3,
   mark 19 4 19,mark 20 4 5,pin 225 5 217]
private def layer18to18 : List Row :=
  [mark 39 1 23,mark 41 1 48,mark 43 1 43,mark 45 1 21,
   mark 48 1 8,mark 49 1 46,mark 51 1 32,mark 57 1 35,
   mark 58 1 27,mark 59 1 2,mark 28 2 7,mark 29 2 28,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 3]
private theorem part18to18 : Slice ChainPanel.latest 18 18 13 850 899 :=
  slices ChainPanel.latest (h:=1300) rows18to18 layer18to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    17 13 [363,707,975,1040] [11,13,14,15,16,18] [851,853,855,858,860,863,866,869,872,876,880,884,888,893,898,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [32,33,34,35,36,37,38,39,40,41,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 869 [851,853,855,858,860,863,866,869] [872,876,880,884,888,893,898,899] (by exact splitCrowded 858 [851,853,855,858] [860,863,866,869] (by exact splitCrowded 853 [851,853] [855,858] (by apply splitCrowded 851 [851] [853] <;> decide +kernel) (by apply splitCrowded 855 [855] [858] <;> decide +kernel)) (by exact splitCrowded 863 [860,863] [866,869] (by apply splitCrowded 860 [860] [863] <;> decide +kernel) (by apply splitCrowded 866 [866] [869] <;> decide +kernel))) (by exact splitCrowded 884 [872,876,880,884] [888,893,898,899] (by exact splitCrowded 876 [872,876] [880,884] (by apply splitCrowded 872 [872] [876] <;> decide +kernel) (by apply splitCrowded 880 [880] [884] <;> decide +kernel)) (by exact splitCrowded 893 [888,893] [898,899] (by apply splitCrowded 888 [888] [893] <;> decide +kernel) (by apply splitCrowded 898 [898] [899] <;> decide +kernel))))

private def rows18to19 : List Row :=
  [mark 39 1 26,mark 58 1 17,mark 31 2 4,mark 38 2 10,
   mark 27 3 3,mark 28 3 5,mark 21 4 6,pin 225 5 196]
private def layer18to19 : List Row :=
  [mark 38 1 8,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 10,
   mark 59 1 51,mark 28 2 6,mark 29 2 33,mark 31 2 26,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 21 3 4,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 16,mark 17 4 18,mark 18 4 3,mark 19 4 19,
   mark 20 4 6,mark 21 4 2]
private theorem part18to19 : Slice ChainPanel.latest 18 19 17 850 899 :=
  slices ChainPanel.latest (h:=1236) rows18to19 layer18to19 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    18 17 [41] [14,17,18] [851,853,855,858,861,864,867,870,874,878,882,886,891,896,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 46 [33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 867 [851,853,855,858,861,864,867] [870,874,878,882,886,891,896,899] (by exact splitCrowded 855 [851,853,855] [858,861,864,867] (by decide +kernel) (by apply splitCrowded 861 [858,861] [864,867] <;> decide +kernel)) (by exact splitCrowded 882 [870,874,878,882] [886,891,896,899] (by apply splitCrowded 874 [870,874] [878,882] <;> decide +kernel) (by apply splitCrowded 891 [886,891] [896,899] <;> decide +kernel)))

theorem band18 : FiniteCuts19227.Band 18 18 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.ChainWindow

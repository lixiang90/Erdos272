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

private def rows21to21 : List Row :=
  [mark 37 1 14,mark 38 1 2,mark 39 1 26,mark 41 1 48,
   mark 42 1 1,mark 44 1 18,mark 46 1 21,mark 49 1 46,
   mark 50 1 15,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 27 3 13,mark 28 3 10,mark 20 4 3,mark 21 4 11,
   mark 22 4 9,mark 23 4 21,mark 20 5 4,pin 225 5 136]
private def layer21to21 : List Row :=
  [mark 38 1 16,mark 40 1 12,mark 43 1 43,mark 45 1 21,
   mark 47 1 53,mark 48 1 8,mark 51 1 32,mark 55 1 31,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 22,
   mark 23 3 4,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 7]
private theorem part21to21 : Slice ChainPanel.latest 21 21 16 850 899 :=
  slices ChainPanel.latest (h:=1032) rows21to21 layer21to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    20 16 [298,517,727,825] [11,14,16,17,18,21] [850,851,852,853,854,855,856,858,860,862,864,866,868,870,872,874,876,879,882,885,888,891,894,897,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 866 [850,851,852,853,854,855,856,858,860,862,864,866] [868,870,872,874,876,879,882,885,888,891,894,897,899] (by exact splitCrowded 855 [850,851,852,853,854,855] [856,858,860,862,864,866] (by exact splitCrowded 852 [850,851,852] [853,854,855] (by exact splitCrowded 850 [850] [851,852] (by decide +kernel) (by apply splitCrowded 851 [851] [852] <;> decide +kernel)) (by exact splitCrowded 853 [853] [854,855] (by decide +kernel) (by apply splitCrowded 854 [854] [855] <;> decide +kernel))) (by exact splitCrowded 860 [856,858,860] [862,864,866] (by exact splitCrowded 856 [856] [858,860] (by decide +kernel) (by apply splitCrowded 858 [858] [860] <;> decide +kernel)) (by exact splitCrowded 862 [862] [864,866] (by decide +kernel) (by apply splitCrowded 864 [864] [866] <;> decide +kernel)))) (by exact splitCrowded 879 [868,870,872,874,876,879] [882,885,888,891,894,897,899] (by exact splitCrowded 872 [868,870,872] [874,876,879] (by exact splitCrowded 868 [868] [870,872] (by decide +kernel) (by apply splitCrowded 870 [870] [872] <;> decide +kernel)) (by exact splitCrowded 874 [874] [876,879] (by decide +kernel) (by apply splitCrowded 876 [876] [879] <;> decide +kernel))) (by exact splitCrowded 888 [882,885,888] [891,894,897,899] (by exact splitCrowded 882 [882] [885,888] (by decide +kernel) (by apply splitCrowded 885 [885] [888] <;> decide +kernel)) (by exact splitCrowded 894 [891,894] [897,899] (by apply splitCrowded 891 [891] [894] <;> decide +kernel) (by apply splitCrowded 897 [897] [899] <;> decide +kernel)))))

private def rows21to22 : List Row :=
  [mark 41 1 48,mark 43 1 18,mark 35 2 1,mark 36 2 6,
   mark 37 2 10,mark 27 3 2,mark 28 3 10,mark 29 3 9,
   mark 21 5 6,pin 225 5 120]
private def layer21to22 : List Row :=
  [mark 37 1 26,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 42 1 1,mark 43 1 25,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 16,mark 29 2 24,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 27,
   mark 23 3 8,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 17,mark 21 4 5,mark 22 4 9,mark 23 4 18]
private theorem part21to22 : Slice ChainPanel.latest 21 22 20 850 899 :=
  slices ChainPanel.latest (h:=1001) rows21to22 layer21to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    21 20 [71] [16,20,21] [853,858,863,868,873,880,886,893,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 868 [853,858,863,868] [873,880,886,893,899] (by apply splitCrowded 858 [853,858] [863,868] <;> decide +kernel) (by apply splitCrowded 880 [873,880] [886,893,899] <;> decide +kernel))

theorem band21 : FiniteCuts19227.Band 21 21 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part21to21 part21to22

end JSP233.ChainWindow

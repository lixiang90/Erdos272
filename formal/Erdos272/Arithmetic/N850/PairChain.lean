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

private def rows22to22 : List Row :=
  [mark 39 1 26,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 47 1 53,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 53 1 60,mark 54 1 9,mark 27 3 15,
   mark 28 3 10,mark 29 3 9,mark 21 4 5,mark 22 4 9,
   mark 23 4 18,mark 21 5 6,pin 225 5 120]
private def layer22to22 : List Row :=
  [mark 37 1 26,mark 38 1 17,mark 40 1 12,mark 41 1 48,
   mark 43 1 1,mark 46 1 21,mark 48 1 8,mark 52 1 22,
   mark 55 1 16,mark 29 2 24,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 10,mark 23 3 8,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 4]
private theorem part22to22 : Slice ChainPanel.latest 22 22 17 850 899 :=
  slices ChainPanel.latest (h:=1001) rows22to22 layer22to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55]
    21 17 [328,518,703,800] [11,15,17,18,19,22] [851,854,857,860,863,866,869,872,876,880,884,888,892,897,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 869 [851,854,857,860,863,866,869] [872,876,880,884,888,892,897,899] (by exact splitCrowded 857 [851,854,857] [860,863,866,869] (by exact splitCrowded 851 [851] [854,857] (by decide +kernel) (by apply splitCrowded 854 [854] [857] <;> decide +kernel)) (by exact splitCrowded 863 [860,863] [866,869] (by apply splitCrowded 860 [860] [863] <;> decide +kernel) (by apply splitCrowded 866 [866] [869] <;> decide +kernel))) (by exact splitCrowded 884 [872,876,880,884] [888,892,897,899] (by exact splitCrowded 876 [872,876] [880,884] (by apply splitCrowded 872 [872] [876] <;> decide +kernel) (by apply splitCrowded 880 [880] [884] <;> decide +kernel)) (by exact splitCrowded 892 [888,892] [897,899] (by apply splitCrowded 888 [888] [892] <;> decide +kernel) (by apply splitCrowded 897 [897] [899] <;> decide +kernel))))

private def rows22to23 : List Row :=
  [mark 52 1 22,mark 53 1 49,mark 35 2 3,mark 36 2 6,
   mark 37 2 25,mark 29 3 8,mark 23 4 6,mark 24 4 4,
   mark 25 4 7,mark 21 6 4,pin 225 5 107]
private def layer22to23 : List Row :=
  [mark 37 1 11,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 53 1 12,
   mark 54 1 9,mark 55 1 29,mark 29 2 22,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 26,
   mark 25 3 14,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 4,mark 22 4 9,mark 23 4 20]
private theorem part22to23 : Slice ChainPanel.latest 22 23 21 850 899 :=
  slices ChainPanel.latest (h:=1001) rows22to23 layer22to23 [13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55]
    22 21 [73] [17,22] [853,858,863,868,873,879,885,891,898,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 35 [13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 873 [853,858,863,868,873] [879,885,891,898,899] <;> decide +kernel)

theorem band22 : FiniteCuts19227.Band 22 22 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.ChainWindow

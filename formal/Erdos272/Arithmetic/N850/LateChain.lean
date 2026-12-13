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

private def rows23to23 : List Row :=
  [mark 41 1 48,mark 42 1 1,mark 43 1 30,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 25,mark 36 2 6,mark 37 2 14,mark 28 3 7,
   mark 29 3 1,mark 21 4 10,mark 22 4 9,mark 23 4 25,
   pin 225 5 110]
private def layer23to23 : List Row :=
  [mark 37 1 22,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 43 1 14,mark 49 1 46,mark 50 1 15,mark 29 2 32,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 1,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 4]
private theorem part23to23 : Slice ChainPanel.latest 23 23 18 850 899 :=
  slices ChainPanel.latest (h:=1000) rows23to23 layer23to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55]
    22 18 [346,524,692,797] [12,16,18,20,23] [852,856,860,864,868,872,876,881,886,892,898,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [34,35,36,37,38,39,40,41,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 872 [852,856,860,864,868,872] [876,881,886,892,898,899] (by exact splitCrowded 860 [852,856,860] [864,868,872] (by apply splitCrowded 852 [852] [856,860] <;> decide +kernel) (by apply splitCrowded 864 [864] [868,872] <;> decide +kernel)) (by exact splitCrowded 886 [876,881,886] [892,898,899] (by apply splitCrowded 876 [876] [881,886] <;> decide +kernel) (by apply splitCrowded 892 [892] [898,899] <;> decide +kernel)))

private def rows23to24 : List Row :=
  [mark 44 1 18,mark 46 1 21,mark 54 1 9,mark 55 1 29,
   mark 37 2 28,mark 29 3 20,mark 23 4 1,mark 23 5 10,
   mark 22 7 2,pin 225 5 93]
private def layer23to24 : List Row :=
  [mark 37 1 6,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 45 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 55 1 13,
   mark 56 1 1,mark 29 2 12,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 3,mark 25 3 15,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 3,mark 22 4 7,mark 23 4 15,
   mark 24 4 4,mark 25 4 5]
private theorem part23to24 : Slice ChainPanel.latest 23 24 22 850 899 :=
  slices ChainPanel.latest (h:=1001) rows23to24 layer23to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    23 22 [74] [19,23] [854,859,864,870,876,882,889,896,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 46 [35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 870 [854,859,864,870] [876,882,889,896,899] <;> decide +kernel)

theorem band23 : FiniteCuts19227.Band 23 23 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part23to23 part23to24

end JSP233.ChainWindow

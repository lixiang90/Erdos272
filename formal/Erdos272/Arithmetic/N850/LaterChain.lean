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

private def rows24to24 : List Row :=
  [mark 40 1 4,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 40,
   mark 33 2 6,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 28,mark 25 3 7,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 20,mark 22 4 9,mark 23 4 16,
   mark 24 4 4,mark 25 4 2,mark 23 5 9,pin 225 5 95]
private def layer24to24 : List Row :=
  [mark 37 1 8,mark 38 1 17,mark 39 1 26,mark 40 1 9,
   mark 29 2 14,mark 31 2 30,mark 32 2 16,mark 33 2 14,
   mark 25 3 11]
private theorem part24to24 : Slice ChainPanel.latest 24 24 19 850 899 :=
  slices ChainPanel.latest (h:=1000) rows24to24 layer24to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    23 19 [438,592,739,800] [13,17,21,24] [852,855,858,862,866,870,875,880,885,891,897,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 45 [35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 870 [852,855,858,862,866,870] [875,880,885,891,897,899] (by exact splitCrowded 858 [852,855,858] [862,866,870] (by apply splitCrowded 852 [852] [855,858] <;> decide +kernel) (by apply splitCrowded 862 [862] [866,870] <;> decide +kernel)) (by exact splitCrowded 885 [875,880,885] [891,897,899] (by apply splitCrowded 875 [875] [880,885] <;> decide +kernel) (by apply splitCrowded 891 [891] [897,899] <;> decide +kernel)))

private def rows24to25 : List Row :=
  [mark 45 1 21,mark 48 1 8,mark 49 1 31,mark 52 1 22,
   mark 56 1 13,mark 37 2 32,mark 38 2 7,mark 26 3 2,
   mark 27 3 19,mark 25 4 18,mark 23 6 4,pin 225 5 80]
private def layer24to25 : List Row :=
  [mark 38 1 10,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 46 1 21,
   mark 47 1 53,mark 49 1 15,mark 50 1 15,mark 51 1 32,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 29 2 1,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 5,mark 26 3 9,
   mark 28 3 10,mark 29 3 33,mark 23 4 20,mark 24 4 4,
   mark 25 4 3,mark 23 5 1]
private theorem part24to25 : Slice ChainPanel.latest 24 25 23 850 899 :=
  slices ChainPanel.latest (h:=1000) rows24to25 layer24to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    24 23 [95] [22,24] [853,857,861,866,871,876,882,888,895,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 46 [36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 871 [853,857,861,866,871] [876,882,888,895,899] <;> decide +kernel)

theorem band24 : FiniteCuts19227.Band 24 24 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part24to24 part24to25

end JSP233.ChainWindow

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

private def rows26to26 : List Row :=
  [mark 39 1 22,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 7,mark 31 2 1,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 4,
   mark 27 3 2,mark 28 3 10,mark 29 3 33,mark 31 3 30,
   mark 24 4 4,mark 25 4 20,mark 26 4 11,mark 27 4 4,
   mark 27 5 13,pin 225 5 66]
private def layer26to26 : List Row :=
  []
private theorem part26to26 : Slice ChainPanel.latest 26 26 21 850 899 :=
  slices ChainPanel.latest (h:=1000) rows26to26 layer26to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    25 21 [499,666,750,800] [15,26] [853,858,864,870,876,883,890,898,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 870 [853,858,864,870] [876,883,890,898,899] <;> decide +kernel)

private def rows26to27 : List Row :=
  [mark 48 1 8,mark 55 1 42,mark 56 1 7,mark 57 1 23,
   mark 38 2 16,mark 39 2 20,mark 31 3 2,mark 25 4 11,
   mark 25 5 5,mark 26 6 4,pin 225 5 50]
private def layer26to27 : List Row :=
  [mark 39 1 6,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 56 1 13,
   mark 31 2 6,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 1,
   mark 28 3 1,mark 29 3 33,mark 31 3 23,mark 25 4 4,
   mark 26 4 7,mark 27 4 10,mark 28 4 9,mark 27 5 9]
private theorem part26to27 : Slice ChainPanel.latest 26 27 25 850 899 :=
  slices ChainPanel.latest (h:=1000) rows26to27 layer26to27 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    26 25 [80] [26] [863,878,894,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 37 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36] [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band26 : FiniteCuts19227.Band 26 26 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part26to26 part26to27

end JSP233.ChainWindow

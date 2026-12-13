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

private def rows29to29 : List Row :=
  [mark 33 2 14,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 2,mark 29 3 12,mark 31 3 30,mark 32 3 16,
   mark 33 3 6,mark 27 4 15,mark 28 4 10,mark 29 4 21,
   mark 27 5 4,mark 29 6 1,pin 225 5 31]
private def layer29to29 : List Row :=
  [mark 28 1 27,mark 41 1 46,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 8]
private theorem part29to29 : Slice ChainPanel.latest 29 29 24 850 899 :=
  slices ChainPanel.latest (h:=1001) rows29to29 layer29to29 [17,19,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    28 24 [329,665,749,799] [29] [857,866,876,887,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 39 [17,19,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38] [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows29to30 : List Row :=
  [mark 55 1 42,mark 56 1 13,mark 57 1 35,mark 58 1 14,
   mark 29 3 1,mark 27 5 2,mark 28 5 1,pin 225 5 25]
private def layer29to30 : List Row :=
  [mark 29 1 70,mark 41 1 40,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 56 1 8,
   mark 33 2 2,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 8,mark 31 3 30,mark 32 3 13,mark 33 3 18,
   mark 28 4 9,mark 29 4 33,mark 32 5 4]
private theorem part29to30 : Slice ChainPanel.latest 29 30 28 850 899 :=
  slices ChainPanel.latest (h:=1001) rows29to30 layer29to30 [19,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    29 28 [30] [29] [884,899]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 40 [19,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39] [40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band29 : FiniteCuts19227.Band 29 29 850 899 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part29to29 part29to30

end JSP233.ChainWindow

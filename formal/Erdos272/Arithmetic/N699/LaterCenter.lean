module

public import Erdos272.Certificates.N712.GapCoreBands
public import Erdos272.Counting.N710.ShortTariff

@[expose] public section
namespace JSP233.CenterWindow
open GapCoreWindow (Slice slices combine)
open RowWindow (Row)
open RowWindow.Row
open GapCorePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows24to24 : List Row :=
  [mark 23 4 18,mark 24 3 9,mark 24 4 3,mark 25 3 16,
   mark 26 3 12,mark 27 2 13,mark 27 3 13,mark 28 2 8,
   mark 29 2 28,mark 30 2 11,mark 31 2 23,mark 32 2 16,
   mark 33 1 9,mark 33 2 13,mark 34 1 12,mark 35 1 34,
   mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 20,
   pin 225 5 35]
private def layer24to24 : List Row :=
  []
private theorem part24to24 : Slice ShortPanel.latest 24 24 19 699 703 :=
  slices ShortPanel.latest (h:=700) (ρ:=85) rows24to24 layer24to24 [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]
    23 19 [334,466,525,557] [14,24] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [14,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows24to25 : List Row :=
  [mark 23 6 4,mark 25 4 10,mark 27 3 9,mark 28 3 8,
   mark 29 3 4,mark 33 2 16,mark 34 2 12,mark 35 2 1,
   pin 225 5 21]
private def layer24to25 : List Row :=
  [mark 24 4 11,mark 25 3 5,mark 25 4 2,mark 26 3 12,
   mark 27 3 17,mark 29 2 23,mark 30 2 16,mark 31 2 18,
   mark 32 2 16,mark 33 2 6,mark 35 1 34,mark 36 1 18,
   mark 37 1 22,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 18]
private theorem part24to25 : Slice ShortPanel.latest 24 25 23 699 703 :=
  slices ShortPanel.latest (h:=704) (ρ:=61) rows24to25 layer24to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    24 23 [76] [24] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band24 : FiniteCuts19227.Band 24 24 699 703 :=
  combine ShortPanel.latest (by decide) (by decide) (by decide) part24to24 part24to25

end JSP233.CenterWindow

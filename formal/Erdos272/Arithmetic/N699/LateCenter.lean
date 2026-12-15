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

private def rows23to23 : List Row :=
  [mark 22 4 8,mark 23 3 6,mark 23 4 11,mark 24 3 12,
   mark 25 3 16,mark 26 3 12,mark 27 2 26,mark 27 3 1,
   mark 28 2 8,mark 29 2 28,mark 30 2 7,mark 31 2 27,
   mark 32 1 1,mark 32 2 15,mark 33 1 22,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 9,pin 225 5 54]
private def layer23to23 : List Row :=
  []
private theorem part23to23 : Slice ShortPanel.latest 23 23 18 699 703 :=
  slices ShortPanel.latest (h:=717) (ρ:=72) rows23to23 layer23to23 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44]
    22 18 [358,478,536,563] [11,16,23] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows23to24 : List Row :=
  [mark 22 7 2,mark 23 4 4,mark 24 4 4,mark 26 3 4,
   mark 27 3 13,mark 31 2 5,mark 32 2 16,mark 33 2 14,
   pin 225 5 33]
private def layer23to24 : List Row :=
  [mark 23 4 14,mark 24 3 7,mark 25 3 16,mark 26 3 9,
   mark 27 2 12,mark 28 2 8,mark 29 2 28,mark 30 2 10,
   mark 31 2 20,mark 33 1 8,mark 34 1 12,mark 35 1 34,
   mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 16]
private theorem part23to24 : Slice ShortPanel.latest 23 24 22 699 703 :=
  slices ShortPanel.latest (h:=701) (ρ:=70) rows23to24 layer23to24 [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44]
    23 22 [77] [23] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band23 : FiniteCuts19227.Band 23 23 699 703 :=
  combine ShortPanel.latest (by decide) (by decide) (by decide) part23to23 part23to24

end JSP233.CenterWindow

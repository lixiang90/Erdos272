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

private def rows22to22 : List Row :=
  [mark 21 4 13,mark 22 3 1,mark 22 4 7,mark 23 3 24,
   mark 24 3 5,mark 25 3 20,mark 26 3 5,mark 29 2 30,
   mark 31 2 30,mark 32 2 16,mark 33 1 5,mark 33 2 1,
   mark 34 1 12,mark 35 1 34,mark 36 1 18,mark 37 1 22,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 17,
   pin 225 5 73]
private def layer22to22 : List Row :=
  [mark 24 1 2,mark 26 1 1,mark 26 2 6,mark 27 2 19,
   mark 28 2 10,mark 29 2 4,mark 30 1 4,mark 33 1 17]
private theorem part22to22 : Slice ShortPanel.latest 22 22 17 699 703 :=
  slices ShortPanel.latest (h:=765) (ρ:=71) rows22to22 layer22to22 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]
    21 17 [358,470,572,608] [10,14,17,19,22] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows22to23 : List Row :=
  [mark 22 4 1,mark 22 6 3,mark 23 4 14,mark 25 3 4,
   mark 26 3 12,mark 27 3 3,mark 31 2 23,mark 32 2 14,
   pin 225 5 47]
private def layer22to23 : List Row :=
  [mark 22 4 4,mark 23 3 3,mark 24 3 12,mark 25 3 12,
   mark 27 2 24,mark 28 2 8,mark 29 2 28,mark 30 2 7,
   mark 31 2 4,mark 32 1 2,mark 33 1 22,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22]
private theorem part22to23 : Slice ShortPanel.latest 22 23 21 699 703 :=
  slices ShortPanel.latest (h:=701) (ρ:=72) rows22to23 layer22to23 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]
    22 21 [92] [20,22] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band22 : FiniteCuts19227.Band 22 22 699 703 :=
  combine ShortPanel.latest (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.CenterWindow

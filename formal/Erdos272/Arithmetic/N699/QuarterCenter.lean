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

private def rows25to25 : List Row :=
  [mark 24 4 12,mark 25 3 5,mark 25 4 11,mark 26 3 12,
   mark 27 3 26,mark 28 3 8,mark 29 2 23,mark 29 3 5,
   mark 30 2 16,mark 31 2 18,mark 32 2 16,mark 33 2 22,
   mark 34 2 12,mark 35 1 31,mark 35 2 3,mark 36 1 18,
   mark 37 1 22,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 16,
   pin 225 5 28]
private def layer25to25 : List Row :=
  []
private theorem part25to25 : Slice ShortPanel.latest 25 25 20 699 703 :=
  slices ShortPanel.latest (h:=716) (ρ:=90) rows25to25 layer25to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44]
    24 20 [343,461,537,569] [16,25] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows25to26 : List Row :=
  [mark 25 5 6,mark 26 4 6,mark 27 4 14,mark 29 3 15,
   mark 30 3 7,mark 31 3 1,mark 32 2 10,mark 34 2 12,
   mark 44 1 18,pin 225 5 24]
private def layer25to26 : List Row :=
  [mark 25 4 9,mark 26 4 6,mark 27 3 12,mark 28 3 8,
   mark 29 3 14,mark 31 2 26,mark 32 2 6,mark 33 2 22,
   mark 35 1 4,mark 35 2 30,mark 36 1 18,mark 37 1 22,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 4,mark 45 1 44,
   mark 46 1 16,mark 47 1 35]
private theorem part25to26 : Slice ShortPanel.latest 25 26 24 699 703 :=
  slices ShortPanel.latest (h:=787) (ρ:=64) rows25to26 layer25to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    25 24 [95] [25] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 31 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band25 : FiniteCuts19227.Band 25 25 699 703 :=
  combine ShortPanel.latest (by decide) (by decide) (by decide) part25to25 part25to26

end JSP233.CenterWindow

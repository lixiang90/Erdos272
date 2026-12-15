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

private def rows26to26 : List Row :=
  [mark 25 4 16,mark 26 4 12,mark 27 3 18,mark 27 4 8,
   mark 28 3 8,mark 29 3 28,mark 30 2 5,mark 30 3 2,
   mark 31 2 27,mark 32 2 16,mark 33 2 22,mark 34 2 12,
   mark 35 1 10,mark 35 2 24,mark 36 1 18,mark 37 1 22,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 20,mark 49 1 12,
   pin 225 5 29]
private def layer26to26 : List Row :=
  []
private theorem part26to26 : Slice ShortPanel.latest 26 26 21 699 703 :=
  slices ShortPanel.latest (h:=785) (ρ:=20) rows26to26 layer26to26 [16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]
    25 21 [384,508,572,628] [18,26] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 33 [16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows26to27 : List Row :=
  [mark 25 5 6,mark 26 5 2,mark 27 4 5,mark 36 2 2,
   mark 37 2 22,mark 50 1 8,mark 51 1 44,pin 225 5 24]
private def layer26to27 : List Row :=
  [mark 25 5 6,mark 26 4 10,mark 27 3 2,mark 27 4 18,
   mark 28 3 8,mark 29 3 28,mark 30 3 7,mark 31 2 22,
   mark 31 3 6,mark 32 2 16,mark 33 2 22,mark 34 2 12,
   mark 35 1 3,mark 35 2 31,mark 36 1 12,mark 36 2 4,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 20,mark 49 1 30,
   mark 50 1 16]
private theorem part26to27 : Slice ShortPanel.latest 26 27 25 699 703 :=
  slices ShortPanel.latest (h:=846) (ρ:=0) rows26to27 layer26to27 [16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
    26 25 [57] [26] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 34 [16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band26 : FiniteCuts19227.Band 26 26 699 703 :=
  combine ShortPanel.latest (by decide) (by decide) (by decide) part26to26 part26to27

end JSP233.CenterWindow

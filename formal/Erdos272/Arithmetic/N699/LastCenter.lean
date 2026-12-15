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

private def rows27to27 : List Row :=
  [mark 26 4 12,mark 27 3 7,mark 27 4 19,mark 28 3 8,
   mark 29 2 1,mark 29 3 27,mark 30 2 16,mark 31 2 18,
   mark 32 2 16,mark 33 2 22,mark 34 2 12,mark 35 2 34,
   mark 36 1 8,mark 36 2 10,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 48 1 20,mark 49 1 30,mark 50 1 18,
   pin 225 5 28]
private def layer27to27 : List Row :=
  []
private theorem part27to27 : Slice ShortPanel.latest 27 27 22 699 703 :=
  slices ShortPanel.latest (h:=800) (ρ:=0) rows27to27 layer27to27 [17,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50]
    26 22 [384,525,585,624] [20,27] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 35 [17,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows27to28 : List Row :=
  [mark 31 3 10,mark 32 3 1,mark 38 2 3,mark 51 1 25,
   mark 52 1 18,mark 53 1 22,pin 225 5 25]
private def layer27to28 : List Row :=
  [mark 26 5 10,mark 27 4 16,mark 27 5 3,mark 28 4 10,
   mark 29 3 26,mark 29 4 7,mark 30 1 3,mark 31 3 20,
   mark 32 2 15,mark 33 2 19,mark 34 2 15,mark 35 1 4,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 1 7,
   mark 38 2 7,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 20,mark 49 1 30,
   mark 50 1 24,mark 51 1 25]
private theorem part27to28 : Slice ShortPanel.latest 27 28 26 699 703 :=
  slices ShortPanel.latest (h:=893) (ρ:=0) rows27to28 layer27to28 [17,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
    27 26 [67] [27] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 36 [17,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band27 : FiniteCuts19227.Band 27 27 699 703 :=
  combine ShortPanel.latest (by decide) (by decide) (by decide) part27to27 part27to28

end JSP233.CenterWindow

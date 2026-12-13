module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows27to27 : List Row :=
  [mark 25 5 2,mark 26 5 11,mark 27 4 19,mark 28 4 10,
   mark 29 3 26,mark 29 4 6,mark 31 2 9,mark 31 3 22,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 1 3,mark 38 2 14,
   mark 39 1 26,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 34,pin 225 5 31]
private def layer27to27 : List Row :=
  []
private theorem part27to27 : Slice ChainPanel.latest 27 27 22 775 799 :=
  slices ChainPanel.latest (h:=879) (ρ:=18) rows27to27 layer27to27 [16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
    26 22 [439,586,659,703] [27] [780,787,795,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 36 [16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows27to28 : List Row :=
  [mark 27 5 5,mark 31 3 2,mark 32 3 16,mark 36 2 6,
   mark 37 2 7,mark 40 1 12,mark 44 1 3,mark 54 1 9,
   mark 55 1 42,pin 225 5 26]
private def layer27to28 : List Row :=
  [mark 26 5 6,mark 26 6 4,mark 27 4 7,mark 27 5 7,
   mark 28 4 10,mark 29 3 21,mark 29 4 13,mark 31 3 28,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 37 2 29,
   mark 38 2 17,mark 39 1 10,mark 39 2 16,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 15,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 56 1 11]
private theorem part27to28 : Slice ChainPanel.latest 27 28 26 775 799 :=
  slices ChainPanel.latest (h:=944) (ρ:=0) rows27to28 layer27to28 [17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    27 26 [69] [27] [799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 38 [17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37] [38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band27 : FiniteCuts19227.Band 27 27 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part27to27 part27to28

end JSP233.OffsetWindow

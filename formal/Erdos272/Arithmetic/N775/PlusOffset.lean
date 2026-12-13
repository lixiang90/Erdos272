module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26to26 : List Row :=
  [mark 25 4 6,mark 25 5 13,mark 26 4 11,mark 27 3 7,
   mark 27 4 12,mark 28 3 10,mark 29 3 33,mark 31 2 21,
   mark 31 3 9,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 1 32,mark 37 2 5,
   mark 38 1 17,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 46,pin 225 5 29]
private def layer26to26 : List Row :=
  []
private theorem part26to26 : Slice ChainPanel.latest 26 26 21 775 799 :=
  slices ChainPanel.latest (h:=812) (ρ:=117) rows26to26 layer26to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    25 21 [406,541,609,649] [26] [780,787,794,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows26to27 : List Row :=
  [mark 25 6 4,mark 26 5 5,mark 28 4 5,mark 29 4 6,
   mark 31 3 2,mark 37 2 26,mark 38 2 10,pin 225 5 24]
private def layer26to27 : List Row :=
  [mark 25 5 2,mark 26 5 7,mark 27 4 18,mark 28 4 5,
   mark 29 3 27,mark 31 2 10,mark 31 3 18,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 10,mark 38 1 8,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 2]
private theorem part26to27 : Slice ChainPanel.latest 26 27 25 775 799 :=
  slices ChainPanel.latest (h:=866) (ρ:=66) rows26to27 layer26to27 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52]
    26 25 [80] [26] [799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 35 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band26 : FiniteCuts19227.Band 26 26 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part26to26 part26to27

end JSP233.OffsetWindow

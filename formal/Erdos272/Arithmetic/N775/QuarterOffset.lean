module

public import Erdos272.Certificates.N775.OffsetBands

@[expose] public section
namespace JSP233.OffsetWindow
open RowWindow (Row)
open RowWindow.Row
open OffsetPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25to25 : List Row :=
  [mark 24 6 4,mark 25 4 18,mark 25 5 1,mark 26 4 11,
   mark 27 3 18,mark 27 4 2,mark 28 3 10,mark 29 2 9,
   mark 29 3 23,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 1 4,mark 35 2 25,mark 36 1 6,
   mark 37 1 36,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 16,pin 225 5 29]
private def layer25to25 : List Row :=
  []
private theorem part25to25 : Slice ChainPanel.latest 25 25 20 775 799 :=
  slices ChainPanel.latest (h:=742) (ρ:=98) rows25to25 layer25to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46]
    24 20 [371,494,556,593] [17,25] [779,784,789,794,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows25to26 : List Row :=
  [mark 25 5 13,mark 26 4 3,mark 27 4 10,mark 29 3 19,
   mark 31 3 4,mark 35 2 21,mark 36 2 1,pin 225 5 22]
private def layer25to26 : List Row :=
  [mark 25 4 6,mark 26 4 9,mark 27 3 8,mark 28 3 10,
   mark 29 3 15,mark 31 2 26,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 7,mark 36 1 5,mark 37 1 36,
   mark 38 1 17,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 48]
private theorem part25to26 : Slice ChainPanel.latest 25 26 24 775 799 :=
  slices ChainPanel.latest (h:=780) (ρ:=90) rows25to26 layer25to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
    25 24 [96] [25] [798,799]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band25 : FiniteCuts19227.Band 25 25 775 799 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part25to25 part25to26

end JSP233.OffsetWindow

module

public import Erdos272.Certificates.N750.SpanBands

@[expose] public section
namespace JSP233.SpanWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26to26 : List Row :=
  [mark 25 4 3,mark 25 5 13,mark 26 4 12,mark 27 3 11,
   mark 27 4 15,mark 28 3 8,mark 29 3 28,mark 30 3 7,
   mark 31 2 21,mark 31 3 6,mark 32 2 16,mark 33 2 22,
   mark 34 2 12,mark 35 1 3,mark 35 2 31,mark 36 1 12,
   mark 36 2 6,mark 37 1 19,mark 37 2 3,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 48 1 15,pin 225 5 30]
private def layer26to26 : List Row :=
  []
private theorem part26to26 : Slice ChainPanel.latest 26 26 21 750 763 :=
  slices ChainPanel.latest (h:=820) (ρ:=71) rows26to26 layer26to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48]
    25 21 [402,531,599,649] [26] [753,757,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows26to27 : List Row :=
  [mark 25 6 3,mark 26 5 4,mark 27 4 1,mark 28 4 8,
   mark 29 4 1,mark 36 2 2,mark 37 2 30,mark 38 2 1,
   mark 40 1 12,mark 41 1 40,mark 42 1 9,pin 225 5 25]
private def layer26to27 : List Row :=
  [mark 26 5 9,mark 27 4 24,mark 29 3 27,mark 30 3 14,
   mark 31 2 14,mark 31 3 6,mark 32 2 16,mark 33 2 22,
   mark 34 2 12,mark 35 2 34,mark 36 2 9,mark 38 1 15,
   mark 39 1 38,mark 42 1 11,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 11]
private theorem part26to27 : Slice ChainPanel.latest 26 27 25 750 763 :=
  slices ChainPanel.latest (h:=864) (ρ:=0) rows26to27 layer26to27 [16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52]
    26 25 [76] [26] [763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 35 [16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band26 : FiniteCuts19227.Band 26 26 750 763 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part26to26 part26to27

end JSP233.SpanWindow

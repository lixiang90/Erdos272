module

public import Erdos272.Certificates.N3400.CoverBands

@[expose] public section
namespace JSP233.CoverWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows42 : List Row :=
  [mark 75 1 112,mark 80 1 223,mark 90 1 500,mark 100 1 553,
   mark 225 1 252,mark 60 2 18,mark 65 2 213,mark 70 2 166,
   mark 75 2 124,mark 55 3 123,mark 60 3 135,mark 50 4 86,
   mark 55 4 43,mark 45 5 33,mark 50 5 58,mark 45 6 41,
   mark 45 7 37,mark 45 8 22,mark 40 9 13,pin 225 5 78]
theorem band42 : FiniteCuts19227.Band 42 50 3400 3999 :=
  bands (h:=3280) rows42 [24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,45,50,55,60,65,70,75,80,90,100]
    2293 85 [3864,3999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows51 : List Row :=
  [mark 80 1 211,mark 90 1 500,mark 100 1 553,mark 225 1 330,
   mark 65 2 125,mark 70 2 166,mark 75 2 236,mark 80 2 12,
   mark 60 3 132,mark 65 3 89,mark 55 4 123,mark 60 4 20,
   mark 50 5 15,mark 55 5 42]
theorem band51 : FiniteCuts19227.Band 51 113 3400 3999 :=
  bands (h:=3280) rows51 [35,42,44,45,46,47,48,49,50,55,60,65,70,75,80,90,100]
    3280 0 [3999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.CoverWindow

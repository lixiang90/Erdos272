module

public import Erdos272.Certificates.N2600.FrontierBands

@[expose] public section
namespace JSP233.FrontierWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows35 : List Row :=
  [mark 65 1 105,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 102,mark 50 2 9,mark 55 2 165,
   mark 60 2 152,mark 65 2 109,mark 45 3 61,mark 50 3 135,
   mark 40 4 65,mark 45 4 71,mark 40 5 24,mark 40 6 31,
   mark 40 7 12,mark 40 8 11,pin 225 5 202]
theorem band35 : FiniteCuts19227.Band 35 38 2600 2999 :=
  bands (h:=2700) rows35 [20,21,22,23,24,25,26,27,28,29,31,32,33,40,45,50,55,60,65,70,75,80,90,100]
    1337 229 [2653,2726,2821,2940,2999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows39 : List Row :=
  [mark 70 1 152,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 239,mark 55 2 65,mark 60 2 152,mark 65 2 213,
   mark 70 2 14,mark 50 3 97,mark 55 3 100,mark 45 4 74,
   mark 50 4 46,mark 40 5 4,mark 45 5 57,mark 40 6 41,
   mark 40 7 13,mark 40 8 27,mark 40 10 8,pin 225 5 64]
theorem band39 : FiniteCuts19227.Band 39 43 2600 2999 :=
  bands (h:=2700) rows39 [23,24,25,26,27,28,29,31,32,33,34,35,36,40,45,50,55,60,65,70,75,80,90,100]
    1878 72 [2852,2999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows44 : List Row :=
  [mark 70 1 87,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 303,mark 60 2 110,mark 65 2 213,mark 70 2 79,
   mark 50 3 6,mark 55 3 165,mark 60 3 42,mark 50 4 109,
   mark 45 5 45,mark 50 5 28,mark 45 6 29,mark 45 7 9]
theorem band44 : FiniteCuts19227.Band 44 113 2600 2999 :=
  bands (h:=2700) rows44 [28,32,35,36,37,38,39,40,41,45,50,55,60,65,70,75,80,90,100]
    2699 0 [2814,2999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.FrontierWindow

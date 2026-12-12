module

public import Erdos272.Certificates.N3400.CoverBands

@[expose] public section
namespace JSP233.CoverWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26 : List Row :=
  [mark 65 1 152,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 360,mark 50 2 143,mark 55 2 165,
   mark 60 2 152,mark 65 2 62,mark 40 3 134,mark 45 3 131,
   mark 40 4 153,mark 40 5 12,pin 225 5 524]
theorem band26 : FiniteCuts19227.Band 26 29 3400 3999 :=
  bands (h:=3280) rows26 [15,16,17,18,19,20,21,22,23,24,40,45,50,55,60,65,70,75,80,90,100]
    1069 569 [3558,3723,3888,3999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 65 1 81,mark 70 1 166,mark 75 1 236,mark 80 1 223,
   mark 90 1 500,mark 100 1 425,mark 50 2 79,mark 55 2 165,
   mark 60 2 152,mark 65 2 133,mark 40 3 67,mark 45 3 131,
   mark 50 3 65,mark 40 4 144,mark 40 5 28,pin 225 5 459]
theorem band30 : FiniteCuts19227.Band 30 34 3400 3999 :=
  bands (h:=3280) rows30 [18,19,21,22,23,24,25,26,27,28,40,45,50,55,60,65,70,75,80,90,100]
    1183 501 [3524,3667,3825,3990,3999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows35 : List Row :=
  [mark 70 1 97,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 553,mark 225 1 13,mark 55 2 97,mark 60 2 152,
   mark 65 2 213,mark 70 2 70,mark 45 3 32,mark 50 3 143,
   mark 55 3 69,mark 40 4 65,mark 45 4 100,mark 40 5 24,
   mark 40 6 31,mark 40 7 12,mark 40 8 11,pin 225 5 318]
theorem band35 : FiniteCuts19227.Band 35 41 3400 3999 :=
  bands (h:=3280) rows35 [20,21,22,23,24,25,26,27,28,29,31,32,33,40,45,50,55,60,65,70,75,80,90,100]
    1484 349 [3492,3605,3739,3889,3999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.CoverWindow

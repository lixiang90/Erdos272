module

public import Erdos272.Certificates.N2300.ClippedBands

@[expose] public section
namespace JSP233.ClippedWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22 : List Row :=
  [mark 50 1 43,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 236,mark 80 1 219,mark 40 2 150,
   mark 45 2 131,mark 50 2 100,mark 40 3 197,pin 225 4 507]
theorem band22 : FiniteCuts19227.Band 22 23 2300 2599 :=
  bands (h:=2400) rows22 [13,15,16,17,18,19,20,40,45,50,55,60,65,70,75,80]
    646 554 [2320,2343,2368,2394,2422,2450,2482,2515,2548,2580,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 55 1 82,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 119,mark 40 2 32,
   mark 45 2 131,mark 50 2 143,mark 55 2 83,mark 40 3 194,
   mark 40 4 101,pin 225 5 384]
theorem band24 : FiniteCuts19227.Band 24 25 2300 2599 :=
  bands (h:=2400) rows24 [15,16,17,18,19,20,21,22,40,45,50,55,60,65,70,75,80,90]
    761 439 [2305,2312,2320,2328,2337,2347,2358,2372,2387,2403,2420,2438,2457,2477,2496,2517,2538,2559,2580,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows26 : List Row :=
  [mark 55 1 52,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 155,mark 45 2 119,
   mark 50 2 143,mark 55 2 114,mark 40 3 179,mark 45 3 13,
   mark 40 4 109,mark 40 5 11,pin 225 5 349]
theorem band26 : FiniteCuts19227.Band 26 26 2300 2599 :=
  bands (h:=2400) rows26 [15,16,17,18,19,20,21,22,23,40,45,50,55,60,65,70,75,80,90]
    798 400 [2331,2368,2410,2457,2510,2568,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.ClippedWindow

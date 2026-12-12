module

public import Erdos272.Certificates.N2300.ClippedBands

@[expose] public section
namespace JSP233.ClippedWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows15 : List Row :=
  [mark 40 1 413,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 184,pin 225 2 1157]
theorem band15 : FiniteCuts19227.Band 15 17 2300 2599 :=
  bands (h:=2400) rows15 [10,12,13,40,45,50,55,60,65]
    59 1141 [2368,2442,2516,2587,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows18 : List Row :=
  [mark 45 1 131,mark 50 1 143,mark 55 1 165,mark 60 1 152,
   mark 65 1 213,mark 70 1 166,mark 75 1 222,mark 40 2 393,
   pin 225 3 740]
theorem band18 : FiniteCuts19227.Band 18 19 2300 2599 :=
  bands (h:=2400) rows18 [11,13,14,15,16,40,45,50,55,60,65,70,75]
    432 768 [2348,2397,2445,2493,2538,2580,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows20 : List Row :=
  [mark 45 1 107,mark 50 1 143,mark 55 1 165,mark 60 1 152,
   mark 65 1 213,mark 70 1 166,mark 75 1 236,mark 80 1 16,
   mark 40 2 358,mark 45 2 25,mark 40 3 15,pin 225 3 711]
theorem band20 : FiniteCuts19227.Band 20 21 2300 2599 :=
  bands (h:=2400) rows20 [13,15,16,17,40,45,50,55,60,65,70,75,80]
    456 742 [2333,2370,2409,2450,2496,2542,2588,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.ClippedWindow

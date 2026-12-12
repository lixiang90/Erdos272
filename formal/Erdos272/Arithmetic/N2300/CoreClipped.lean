module

public import Erdos272.Certificates.N2300.ClippedBands

@[expose] public section
namespace JSP233.ClippedWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows27 : List Row :=
  [mark 55 1 22,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 169,mark 45 2 110,
   mark 50 2 143,mark 55 2 144,mark 40 3 154,mark 45 3 22,
   mark 40 4 111,mark 40 5 14,pin 225 5 335]
theorem band27 : FiniteCuts19227.Band 27 27 2300 2599 :=
  bands (h:=2400) rows27 [16,17,19,20,21,22,23,24,25,40,45,50,55,60,65,70,75,80,90]
    830 384 [2329,2365,2408,2457,2512,2574,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows28 : List Row :=
  [mark 55 1 18,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 182,mark 45 2 90,
   mark 50 2 143,mark 55 2 148,mark 40 3 155,mark 45 3 42,
   mark 40 4 95,mark 40 5 18,pin 225 5 322]
theorem band28 : FiniteCuts19227.Band 28 28 2300 2599 :=
  bands (h:=2400) rows28 [17,19,21,22,23,24,25,26,40,45,50,55,60,65,70,75,80,90]
    858 370 [2324,2353,2392,2439,2494,2556,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows29 : List Row :=
  [mark 60 1 136,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 208,mark 45 2 65,mark 50 2 143,
   mark 55 2 165,mark 60 2 17,mark 40 3 114,mark 45 3 67,
   mark 40 4 116,mark 40 5 6,mark 40 6 13,pin 225 5 296]
theorem band29 : FiniteCuts19227.Band 29 29 2300 2599 :=
  bands (h:=2400) rows29 [17,19,21,22,23,24,25,26,27,40,45,50,55,60,65,70,75,80,90]
    918 340 [2322,2350,2384,2425,2477,2538,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.ClippedWindow

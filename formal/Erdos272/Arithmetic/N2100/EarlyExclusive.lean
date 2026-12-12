module

public import Erdos272.Certificates.N2100.ExclusiveBands

@[expose] public section
namespace JSP233.ExclusiveWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19 : List Row :=
  [mark 40 1 21,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 213,mark 70 1 166,mark 75 1 79,
   mark 40 2 355,pin 225 3 658]
theorem band19 : FiniteCuts19227.Band 19 20 2100 2299 :=
  bands (h:=2175) rows19 [12,14,15,16,17,40,45,50,55,60,65,70,75]
    409 678 [2106,2113,2121,2131,2142,2153,2164,2176,2188,2200,2212,2224,2236,2248,2260,2272,2282,2292,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows21 : List Row :=
  [mark 50 1 105,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 236,mark 80 1 33,mark 40 2 190,
   mark 45 2 131,mark 50 2 39,mark 40 3 164,pin 225 4 469]
theorem band21 : FiniteCuts19227.Band 21 21 2100 2299 :=
  bands (h:=2175) rows21 [13,15,16,17,18,19,40,45,50,55,60,65,70,75,80]
    589 497 [2123,2147,2172,2197,2222,2247,2273,2298,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows22 : List Row :=
  [mark 50 1 100,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 236,mark 80 1 51,mark 40 2 169,
   mark 45 2 131,mark 50 2 44,mark 40 3 179,pin 225 4 451]
theorem band22 : FiniteCuts19227.Band 22 22 2100 2299 :=
  bands (h:=2175) rows22 [13,15,16,17,18,19,20,40,45,50,55,60,65,70,75,80]
    607 479 [2122,2146,2172,2200,2228,2256,2285,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.ExclusiveWindow

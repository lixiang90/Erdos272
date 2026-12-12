module

public import Erdos272.Certificates.N2100.ExclusiveBands

@[expose] public section
namespace JSP233.ExclusiveWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows14 : List Row :=
  [mark 40 1 425,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 70,pin 225 2 1047]
theorem band14 : FiniteCuts19227.Band 14 16 2100 2299 :=
  bands (h:=2175) rows14 [9,11,12,40,45,50,55,60,65]
    50 1037 [2122,2144,2165,2185,2204,2222,2239,2256,2271,2285,2298,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows17 : List Row :=
  [mark 40 1 379,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 111,mark 40 2 23,pin 225 2 1005]
theorem band17 : FiniteCuts19227.Band 17 17 2100 2299 :=
  bands (h:=2175) rows17 [11,12,13,14,15,40,45,50,55,60,65]
    88 999 [2173,2255,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows18 : List Row :=
  [mark 40 1 38,mark 45 1 131,mark 50 1 143,mark 55 1 165,
   mark 60 1 152,mark 65 1 213,mark 70 1 166,mark 75 1 72,
   mark 40 2 356,pin 225 3 665]
theorem band18 : FiniteCuts19227.Band 18 18 2100 2299 :=
  bands (h:=2175) rows18 [11,13,14,15,16,40,45,50,55,60,65,70,75]
    406 681 [2144,2190,2236,2280,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.ExclusiveWindow

module

public import Erdos272.Certificates.N2100.ExclusiveBands

@[expose] public section
namespace JSP233.ExclusiveWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23 : List Row :=
  [mark 50 1 75,mark 55 1 165,mark 60 1 152,mark 65 1 213,
   mark 70 1 166,mark 75 1 236,mark 80 1 70,mark 40 2 158,
   mark 45 2 131,mark 50 2 69,mark 40 3 163,mark 40 4 17,
   pin 225 4 432]
theorem band23 : FiniteCuts19227.Band 23 23 2100 2299 :=
  bands (h:=2175) rows23 [13,14,15,16,17,18,19,20,21,40,45,50,55,60,65,70,75,80]
    625 459 [2114,2130,2148,2167,2188,2212,2239,2266,2294,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 55 1 150,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 162,mark 40 2 62,mark 45 2 131,
   mark 50 2 143,mark 55 2 16,mark 40 3 176,mark 40 4 90,
   pin 225 5 339]
theorem band24 : FiniteCuts19227.Band 24 24 2100 2299 :=
  bands (h:=2175) rows24 [15,16,17,18,19,20,21,22,40,45,50,55,60,65,70,75,80]
    716 370 [2112,2128,2144,2160,2179,2200,2220,2241,2263,2285,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows25 : List Row :=
  [mark 55 1 115,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 181,mark 40 2 29,mark 45 2 131,
   mark 50 2 143,mark 55 2 51,mark 40 3 171,mark 40 4 103,
   pin 225 5 320]
theorem band25 : FiniteCuts19227.Band 25 25 2100 2299 :=
  bands (h:=2175) rows25 [15,16,17,18,19,20,21,22,23,40,45,50,55,60,65,70,75,80]
    749 350 [2115,2133,2154,2177,2201,2227,2255,2284,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.ExclusiveWindow

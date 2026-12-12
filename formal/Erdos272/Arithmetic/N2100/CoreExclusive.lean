module

public import Erdos272.Certificates.N2100.ExclusiveBands

@[expose] public section
namespace JSP233.ExclusiveWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26 : List Row :=
  [mark 55 1 130,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 187,mark 40 2 28,mark 45 2 131,
   mark 50 2 143,mark 55 2 36,mark 40 3 173,mark 40 4 98,
   pin 225 5 314]
theorem band26 : FiniteCuts19227.Band 26 26 2100 2299 :=
  bands (h:=2175) rows26 [16,17,19,20,21,22,23,24,40,45,50,55,60,65,70,75,80]
    761 344 [2111,2124,2139,2156,2176,2200,2226,2256,2288,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows27 : List Row :=
  [mark 55 1 90,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 212,mark 40 2 9,mark 45 2 131,
   mark 50 2 143,mark 55 2 76,mark 40 3 157,mark 40 4 100,
   mark 40 5 14,pin 225 5 290]
theorem band27 : FiniteCuts19227.Band 27 27 2100 2299 :=
  bands (h:=2175) rows27 [16,17,19,20,21,22,23,24,25,40,45,50,55,60,65,70,75,80]
    812 318 [2112,2126,2142,2160,2183,2208,2236,2268,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows28 : List Row :=
  [mark 55 1 86,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 2,mark 45 2 120,
   mark 50 2 143,mark 55 2 80,mark 40 3 166,mark 45 3 12,
   mark 40 4 84,mark 40 5 18,pin 225 5 277]
theorem band28 : FiniteCuts19227.Band 28 28 2100 2299 :=
  bands (h:=2175) rows28 [17,19,21,22,23,24,25,26,40,45,50,55,60,65,70,75,80,90]
    840 304 [2109,2120,2135,2152,2172,2196,2224,2256,2292,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.ExclusiveWindow

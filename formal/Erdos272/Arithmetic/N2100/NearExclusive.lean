module

public import Erdos272.Certificates.N2100.ExclusiveBands

@[expose] public section
namespace JSP233.ExclusiveWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows29 : List Row :=
  [mark 55 1 51,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 28,mark 45 2 95,
   mark 50 2 143,mark 55 2 115,mark 40 3 125,mark 45 3 37,
   mark 40 4 105,mark 40 5 6,mark 40 6 13,pin 225 5 251]
theorem band29 : FiniteCuts19227.Band 29 29 2100 2299 :=
  bands (h:=2175) rows29 [17,19,21,22,23,24,25,26,27,40,45,50,55,60,65,70,75,80,90]
    896 276 [2112,2128,2147,2170,2198,2231,2268,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 55 1 48,mark 60 1 152,mark 65 1 213,mark 70 1 166,
   mark 75 1 236,mark 80 1 223,mark 90 1 41,mark 45 2 83,
   mark 50 2 143,mark 55 2 118,mark 40 3 122,mark 45 3 49,
   mark 40 4 89,mark 40 5 28,pin 225 5 238]
theorem band30 : FiniteCuts19227.Band 30 30 2100 2299 :=
  bands (h:=2175) rows30 [18,19,21,22,23,24,25,26,27,28,40,45,50,55,60,65,70,75,80,90]
    924 262 [2115,2135,2160,2193,2233,2280,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 60 1 148,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 69,mark 45 2 41,mark 50 2 143,
   mark 55 2 165,mark 60 2 5,mark 40 3 72,mark 45 3 91,
   mark 40 4 98,mark 40 5 18,mark 40 6 18,pin 225 5 210]
theorem band31 : FiniteCuts19227.Band 31 31 2100 2299 :=
  bands (h:=2175) rows31 [18,19,21,22,23,24,25,26,27,28,29,40,45,50,55,60,65,70,75,80,90]
    986 231 [2123,2154,2192,2239,2297,2299]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.ExclusiveWindow

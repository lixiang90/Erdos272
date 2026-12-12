module

public import Erdos272.Certificates.N2300.ClippedBands

@[expose] public section
namespace JSP233.ClippedWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows30 : List Row :=
  [mark 60 1 132,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 221,mark 45 2 53,mark 50 2 143,
   mark 55 2 165,mark 60 2 21,mark 40 3 111,mark 45 3 79,
   mark 40 4 100,mark 40 5 28,pin 225 5 283]
theorem band30 : FiniteCuts19227.Band 30 30 2300 2599 :=
  bands (h:=2400) rows30 [18,19,21,22,23,24,25,26,27,28,40,45,50,55,60,65,70,75,80,90]
    946 326 [2324,2356,2397,2448,2508,2582,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows31 : List Row :=
  [mark 60 1 81,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 249,mark 45 2 11,mark 50 2 143,
   mark 55 2 165,mark 60 2 72,mark 40 3 61,mark 45 3 121,
   mark 40 4 109,mark 40 5 18,mark 40 6 18,pin 225 5 255]
theorem band31 : FiniteCuts19227.Band 31 31 2300 2599 :=
  bands (h:=2400) rows31 [18,19,21,22,23,24,25,26,27,28,29,40,45,50,55,60,65,70,75,80,90]
    1010 294 [2330,2370,2421,2484,2560,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows32 : List Row :=
  [mark 60 1 86,mark 65 1 213,mark 70 1 166,mark 75 1 236,
   mark 80 1 223,mark 90 1 277,mark 50 2 136,mark 55 2 165,
   mark 60 2 67,mark 40 3 52,mark 45 3 131,mark 50 3 8,
   mark 40 4 101,mark 40 5 32,mark 40 6 11,mark 40 7 12,
   pin 225 5 227]
theorem band32 : FiniteCuts19227.Band 32 33 2300 2599 :=
  bands (h:=2400) rows32 [19,21,22,23,24,25,26,27,28,29,40,45,50,55,60,65,70,75,80,90]
    1072 262 [2304,2311,2320,2332,2348,2368,2397,2432,2476,2529,2592,2599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.ClippedWindow

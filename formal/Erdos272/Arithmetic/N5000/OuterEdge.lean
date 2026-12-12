module

public import Erdos272.Certificates.N5000.EdgeBands

@[expose] public section
namespace JSP233.EdgeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows38 : List Row :=
  [mark 80 1 105,mark 90 1 500,mark 100 1 553,mark 225 1 862,
   mark 65 2 127,mark 70 2 166,mark 75 2 236,mark 80 2 119,
   mark 55 3 84,mark 60 3 152,mark 65 3 87,mark 50 4 103,
   mark 55 4 82,mark 45 5 79,mark 50 5 41,mark 40 6 14,
   mark 45 6 53,mark 40 7 73,mark 40 9 5,pin 225 8 210,
   pin 225 9 29]
theorem band38 : FiniteCuts19227.Band 38 41 5000 5599 :=
  bands (h:=4050) rows38 [22,23,25,26,27,28,29,31,32,33,34,35,40,45,50,55,60,65,70,75,80,90,100]
    2019 338 [5104,5232,5381,5544,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows42 : List Row :=
  [mark 90 1 472,mark 100 1 553,mark 225 1 988,mark 70 2 162,
   mark 75 2 236,mark 80 2 223,mark 90 2 28,mark 60 3 104,
   mark 65 3 213,mark 70 3 4,mark 55 4 118,mark 60 4 49,
   mark 50 5 82,mark 55 5 47,mark 45 6 8,mark 50 6 61,
   mark 45 7 58,mark 45 8 38,mark 45 9 29,pin 225 10 75,
   pin 225 11 36,pin 225 13 2]
theorem band42 : FiniteCuts19227.Band 42 48 5000 5599 :=
  bands (h:=4050) rows42 [24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,45,50,55,60,65,70,75,80,90,100]
    2533 176 [5293,5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows49 : List Row :=
  [mark 90 1 319,mark 100 1 553,mark 225 1 1100,mark 70 2 14,
   mark 75 2 236,mark 80 2 223,mark 90 2 181,mark 65 3 165,
   mark 70 3 152,mark 60 4 136,mark 65 4 49,mark 55 5 76,
   mark 60 5 16,mark 50 6 7,mark 55 6 89,mark 50 7 25,
   mark 50 8 39]
theorem band49 : FiniteCuts19227.Band 49 67 5000 5599 :=
  bands (h:=4050) rows49 [30,33,36,38,39,40,41,43,44,45,46,47,50,55,60,65,70,75,80,90,100]
    4050 0 [5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows68 : List Row :=
  [mark 90 1 367,mark 100 1 553,mark 225 1 1100,mark 70 2 24,
   mark 75 2 236,mark 80 2 223,mark 90 2 133,mark 70 3 137]
theorem band68 : FiniteCuts19227.Band 68 140 5000 5599 :=
  bands (h:=4050) rows68 [53,63,64,65,66,70,75,80,90,100]
    4050 0 [5599]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.EdgeWindow

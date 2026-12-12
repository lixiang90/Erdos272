module

public import Erdos272.Certificates.N4000.IntervalBands

@[expose] public section
namespace JSP233.IntervalWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows34 : List Row :=
  [mark 70 1 134,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 531,mark 55 2 120,mark 60 2 152,mark 65 2 213,
   mark 70 2 32,mark 45 3 85,mark 50 3 143,mark 55 3 46,
   mark 40 4 85,mark 45 4 46,mark 40 5 41,mark 40 6 18,
   mark 40 7 17,pin 225 5 352]
theorem band34 : FiniteCuts19227.Band 34 36 4000 4499 :=
  bands (h:=3280) rows34 [19,20,21,22,23,24,25,26,27,28,29,31,32,40,45,50,55,60,65,70,75,80,90,100]
    1424 380 [4036,4080,4128,4177,4231,4288,4347,4403,4456,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows37 : List Row :=
  [mark 70 1 32,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 553,mark 225 1 69,mark 55 2 32,mark 60 2 152,
   mark 65 2 213,mark 70 2 135,mark 50 3 122,mark 55 3 134,
   mark 45 4 127,mark 50 4 22,mark 40 5 31,mark 45 5 5,
   mark 40 6 47,mark 40 7 3,mark 40 8 17,pin 225 5 262]
theorem band37 : FiniteCuts19227.Band 37 41 4000 4499 :=
  bands (h:=3280) rows37 [21,22,23,25,26,27,28,29,31,32,33,34,35,40,45,50,55,60,65,70,75,80,90,100]
    1614 284 [4061,4132,4212,4296,4384,4472,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows42 : List Row :=
  [mark 75 1 100,mark 80 1 223,mark 90 1 500,mark 100 1 553,
   mark 225 1 252,mark 60 2 6,mark 65 2 213,mark 70 2 166,
   mark 75 2 136,mark 55 3 110,mark 60 3 147,mark 50 4 73,
   mark 55 4 55,mark 45 5 21,mark 50 5 70,mark 45 6 41,
   mark 45 7 37,mark 45 8 22,mark 45 9 13,pin 225 5 78]
theorem band42 : FiniteCuts19227.Band 42 49 4000 4499 :=
  bands (h:=3280) rows42 [24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,45,50,55,60,65,70,75,80,90,100]
    2298 84 [4380,4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows50 : List Row :=
  [mark 75 1 26,mark 80 1 223,mark 90 1 500,mark 100 1 553,
   mark 225 1 330,mark 65 2 118,mark 70 2 166,mark 75 2 210,
   mark 55 3 5,mark 60 3 152,mark 65 3 96,mark 55 4 143,
   mark 50 5 61,mark 55 5 17]
theorem band50 : FiniteCuts19227.Band 50 113 4000 4499 :=
  bands (h:=3280) rows50 [33,40,42,43,44,45,46,47,48,50,55,60,65,70,75,80,90,100]
    3280 0 [4499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.IntervalWindow

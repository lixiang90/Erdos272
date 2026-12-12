module

public import Erdos272.Certificates.N4500.PrimitiveBands

@[expose] public section
namespace JSP233.PrimitiveWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows38 : List Row :=
  [mark 75 1 152,mark 80 1 223,mark 90 1 500,mark 100 1 553,
   mark 225 1 389,mark 60 2 116,mark 65 2 213,mark 70 2 166,
   mark 75 2 85,mark 50 3 88,mark 55 3 165,mark 60 3 36,
   mark 45 4 108,mark 50 4 56,mark 40 5 32,mark 45 5 23,
   mark 40 6 21,mark 40 7 35,mark 40 9 5,pin 225 5 306]
theorem band38 : FiniteCuts19227.Band 38 42 4500 4999 :=
  bands (h:=3645) rows38 [22,23,25,26,27,28,29,31,32,33,34,35,36,40,45,50,55,60,65,70,75,80,90,100]
    1771 328 [4554,4620,4697,4785,4881,4984,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows43 : List Row :=
  [mark 80 1 113,mark 90 1 500,mark 100 1 553,mark 225 1 610,
   mark 65 2 87,mark 70 2 166,mark 75 2 236,mark 80 2 111,
   mark 60 3 152,mark 65 3 126,mark 55 4 165,mark 60 4 1,
   mark 50 5 72,mark 50 6 71,mark 45 7 29,mark 50 7 2,
   mark 45 8 30,mark 45 9 17,mark 45 10 8,mark 40 12 5,
   mark 45 12 1,pin 225 5 86]
theorem band43 : FiniteCuts19227.Band 43 48 4500 4999 :=
  bands (h:=3645) rows43 [25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,45,50,55,60,65,70,75,80,90,100]
    2559 92 [4928,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows49 : List Row :=
  [mark 80 1 22,mark 90 1 500,mark 100 1 553,mark 225 1 695,
   mark 70 2 149,mark 75 2 236,mark 80 2 202,mark 60 3 53,
   mark 65 3 213,mark 70 3 17,mark 55 4 65,mark 60 4 100,
   mark 55 5 79,mark 50 6 65,mark 55 6 22,mark 50 7 5]
theorem band49 : FiniteCuts19227.Band 49 67 4500 4999 :=
  bands (h:=3645) rows49 [31,36,39,41,43,44,45,46,47,50,55,60,65,70,75,80,90,100]
    3645 0 [4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows68 : List Row :=
  [mark 80 1 70,mark 90 1 500,mark 100 1 553,mark 225 1 695,
   mark 70 2 159,mark 75 2 236,mark 80 2 154,mark 70 3 2]
theorem band68 : FiniteCuts19227.Band 68 125 4500 4999 :=
  bands (h:=3645) rows68 [53,63,64,65,66,70,75,80,90,100]
    3645 0 [4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.PrimitiveWindow

module

public import Erdos272.Certificates.N4500.PrimitiveBands

@[expose] public section
namespace JSP233.PrimitiveWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows31 : List Row :=
  [mark 70 1 108,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 553,mark 225 1 170,mark 50 2 9,mark 55 2 165,
   mark 60 2 152,mark 65 2 213,mark 70 2 59,mark 40 3 20,
   mark 45 3 131,mark 50 3 134,mark 40 4 172,mark 40 5 14,
   pin 225 5 525]
theorem band31 : FiniteCuts19227.Band 31 32 4500 4999 :=
  bands (h:=3645) rows31 [19,22,23,24,25,26,27,28,29,40,45,50,55,60,65,70,75,80,90,100]
    1311 559 [4518,4542,4564,4593,4625,4664,4704,4751,4800,4852,4902,4959,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows33 : List Row :=
  [mark 70 1 49,mark 75 1 236,mark 80 1 223,mark 90 1 500,
   mark 100 1 553,mark 225 1 232,mark 55 2 125,mark 60 2 152,
   mark 65 2 213,mark 70 2 118,mark 45 3 88,mark 50 3 143,
   mark 55 3 40,mark 40 4 129,mark 45 4 44,mark 40 5 26,
   mark 40 6 21,pin 225 5 463]
theorem band33 : FiniteCuts19227.Band 33 34 4500 4999 :=
  bands (h:=3645) rows33 [19,21,22,23,24,25,26,27,28,29,31,40,45,50,55,60,65,70,75,80,90,100]
    1440 494 [4544,4592,4650,4715,4788,4870,4950,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows35 : List Row :=
  [mark 75 1 224,mark 80 1 223,mark 90 1 500,mark 100 1 553,
   mark 225 1 305,mark 55 2 48,mark 60 2 152,mark 65 2 213,
   mark 70 2 166,mark 75 2 13,mark 45 3 14,mark 50 3 143,
   mark 55 3 118,mark 40 4 65,mark 45 4 118,mark 40 5 24,
   mark 40 6 31,mark 40 7 12,mark 40 8 11,pin 225 5 391]
theorem band35 : FiniteCuts19227.Band 35 37 4500 4999 :=
  bands (h:=3645) rows35 [20,21,22,23,24,25,26,27,28,29,31,32,33,40,45,50,55,60,65,70,75,80,90,100]
    1589 418 [4528,4563,4607,4653,4709,4773,4842,4914,4987,4999]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.PrimitiveWindow

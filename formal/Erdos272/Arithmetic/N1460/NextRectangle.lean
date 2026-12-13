module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.RectangleWindow
open MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25 : List Row :=
  [mark 47 1 70,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 28,mark 37 2 41,
   mark 39 2 43,mark 41 2 60,mark 43 2 44,mark 45 2 39,
   mark 47 2 4,mark 31 3 30,mark 33 3 35,mark 35 3 43,
   mark 37 3 1,mark 27 4 23,mark 29 4 43,mark 25 5 22,
   mark 27 5 7,mark 23 6 2,mark 25 6 2,pin 225 6 140]
theorem band25 : FiniteCuts19227.Band 25 25 1460 1499 :=
  bands (h:=1440) rows25 [15,16,17,18,19,20,21,22,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    17 628 166 [1467,1476,1485,1496,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows26 : List Row :=
  [mark 45 1 10,mark 47 1 74,mark 49 1 54,mark 51 1 47,
   mark 53 1 82,mark 55 1 51,mark 57 1 55,mark 59 1 97,
   mark 61 1 60,mark 63 1 62,mark 65 1 91,mark 67 1 23,
   mark 37 2 36,mark 39 2 43,mark 41 2 60,mark 43 2 44,
   mark 45 2 29,mark 31 3 25,mark 33 3 35,mark 35 3 43,
   mark 37 3 7,mark 27 4 12,mark 29 4 43,mark 31 4 5,
   mark 25 5 20,mark 27 5 18,pin 225 6 125]
theorem band26 : FiniteCuts19227.Band 26 26 1460 1499 :=
  bands (h:=1420) rows26 [15,16,17,18,19,20,21,22,23,24,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    17 650 148 [1476,1496,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RectangleWindow

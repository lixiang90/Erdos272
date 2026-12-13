module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.RectangleWindow
open MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23 : List Row :=
  [mark 45 1 27,mark 47 1 74,mark 49 1 54,mark 51 1 47,
   mark 53 1 82,mark 55 1 51,mark 57 1 55,mark 59 1 97,
   mark 61 1 60,mark 63 1 62,mark 65 1 91,mark 67 1 69,
   mark 33 2 10,mark 35 2 43,mark 37 2 42,mark 39 2 43,
   mark 41 2 60,mark 43 2 44,mark 45 2 12,mark 27 3 13,
   mark 29 3 43,mark 31 3 30,mark 33 3 25,mark 23 4 34,
   mark 25 4 24,mark 27 4 17,pin 225 5 204,pin 225 6 15]
theorem band23 : FiniteCuts19227.Band 23 23 1460 1499 :=
  bands (h:=1560) rows23 [13,14,15,16,17,18,19,20,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    17 542 249 [1463,1468,1473,1479,1485,1493,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 45 1 39,mark 47 1 74,mark 49 1 54,mark 51 1 47,
   mark 53 1 82,mark 55 1 51,mark 57 1 55,mark 59 1 97,
   mark 61 1 60,mark 63 1 62,mark 65 1 91,mark 67 1 19,
   mark 33 2 4,mark 35 2 43,mark 37 2 42,mark 39 2 43,
   mark 41 2 60,mark 43 2 44,mark 27 3 13,mark 29 3 43,
   mark 31 3 30,mark 33 3 32,mark 23 4 14,mark 25 4 24,
   mark 27 4 17,mark 23 5 11,pin 225 5 179,pin 225 6 10]
theorem band24 : FiniteCuts19227.Band 24 24 1460 1499 :=
  bands (h:=1480) rows24 [14,15,16,17,18,19,20,21,22,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    17 556 215 [1460,1462,1464,1466,1469,1472,1476,1480,1484,1489,1495,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RectangleWindow

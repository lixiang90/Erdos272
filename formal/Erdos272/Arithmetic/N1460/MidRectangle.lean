module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.RectangleWindow
open MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20 : List Row :=
  [mark 43 1 29,mark 45 1 39,mark 47 1 74,mark 49 1 54,
   mark 51 1 47,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 62,mark 65 1 91,
   mark 67 1 36,mark 31 2 4,mark 33 2 35,mark 35 2 43,
   mark 37 2 42,mark 39 2 43,mark 41 2 60,mark 43 2 15,
   mark 25 3 23,mark 27 3 30,mark 29 3 43,mark 31 3 26,
   mark 19 4 19,mark 21 4 17,mark 23 4 34,mark 25 4 1,
   pin 225 5 252]
theorem band20 : FiniteCuts19227.Band 20 20 1460 1499 :=
  bands (h:=1560) rows20 [12,13,14,15,16,17,18,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    14 496 284 [1462,1466,1470,1474,1479,1484,1488,1494,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows21 : List Row :=
  [mark 43 1 6,mark 45 1 39,mark 47 1 74,mark 49 1 54,
   mark 51 1 47,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 62,mark 65 1 91,
   mark 67 1 43,mark 33 2 31,mark 35 2 43,mark 37 2 42,
   mark 39 2 43,mark 41 2 60,mark 43 2 38,mark 25 3 5,
   mark 27 3 30,mark 29 3 43,mark 31 3 30,mark 33 3 4,
   mark 21 4 17,mark 23 4 34,mark 25 4 19,pin 225 5 245]
theorem band21 : FiniteCuts19227.Band 21 21 1460 1499 :=
  bands (h:=1560) rows21 [13,14,15,16,17,18,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    15 504 276 [1464,1470,1476,1483,1490,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows22 : List Row :=
  [mark 43 1 11,mark 45 1 39,mark 47 1 74,mark 49 1 54,
   mark 51 1 47,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 62,mark 65 1 91,
   mark 67 1 51,mark 33 2 20,mark 35 2 43,mark 37 2 42,
   mark 39 2 43,mark 41 2 60,mark 43 2 33,mark 25 3 9,
   mark 27 3 30,mark 29 3 43,mark 31 3 30,mark 33 3 15,
   mark 21 4 11,mark 23 4 34,mark 25 4 15,pin 225 5 237]
theorem band22 : FiniteCuts19227.Band 22 22 1460 1499 :=
  bands (h:=1560) rows22 [13,15,16,17,18,19,20,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    16 512 268 [1464,1470,1477,1485,1494,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RectangleWindow

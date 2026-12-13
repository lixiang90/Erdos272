module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20 : List Row :=
  [mark 43 1 17,mark 45 1 39,mark 47 1 74,mark 49 1 54,
   mark 51 1 47,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 62,mark 65 1 91,
   mark 67 1 68,mark 33 2 34,mark 35 2 43,mark 37 2 42,
   mark 39 2 43,mark 41 2 60,mark 43 2 27,mark 25 3 21,
   mark 27 3 30,mark 29 3 43,mark 31 3 30,mark 33 3 2,
   mark 19 4 19,mark 21 4 17,mark 23 4 34,mark 25 4 3,
   pin 225 5 260]
theorem band20 : FiniteCuts19227.Band 20 20 1500 1599 :=
  bands (h:=1600) rows20 [12,13,14,15,16,17,18,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    14 509 290 [1509,1520,1531,1543,1556,1568,1582,1596,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows21 : List Row :=
  [mark 45 1 33,mark 47 1 74,mark 49 1 54,mark 51 1 47,
   mark 53 1 82,mark 55 1 51,mark 57 1 55,mark 59 1 97,
   mark 61 1 60,mark 63 1 62,mark 65 1 91,mark 67 1 72,
   mark 69 1 3,mark 33 2 26,mark 35 2 43,mark 37 2 42,
   mark 39 2 43,mark 41 2 60,mark 43 2 44,mark 45 2 6,
   mark 25 3 3,mark 27 3 30,mark 29 3 43,mark 31 3 30,
   mark 33 3 10,mark 21 4 17,mark 23 4 34,mark 25 4 21,
   pin 225 5 253]
theorem band21 : FiniteCuts19227.Band 21 21 1500 1599 :=
  bands (h:=1600) rows21 [13,14,15,16,17,18,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69]
    15 516 283 [1512,1525,1540,1557,1575,1595,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows22 : List Row :=
  [mark 45 1 38,mark 47 1 74,mark 49 1 54,mark 51 1 47,
   mark 53 1 82,mark 55 1 51,mark 57 1 55,mark 59 1 97,
   mark 61 1 60,mark 63 1 62,mark 65 1 91,mark 67 1 72,
   mark 69 1 11,mark 33 2 15,mark 35 2 43,mark 37 2 42,
   mark 39 2 43,mark 41 2 60,mark 43 2 44,mark 45 2 1,
   mark 25 3 7,mark 27 3 30,mark 29 3 43,mark 31 3 30,
   mark 33 3 21,mark 21 4 11,mark 23 4 34,mark 25 4 17,
   pin 225 5 245]
theorem band22 : FiniteCuts19227.Band 22 22 1500 1599 :=
  bands (h:=1600) rows22 [13,15,16,17,18,19,20,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69]
    16 525 274 [1512,1527,1544,1563,1584,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.MinimumWindow

module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17 : List Row :=
  [mark 35 1 40,mark 37 1 42,mark 39 1 43,mark 41 1 60,
   mark 43 1 44,mark 45 1 39,mark 47 1 74,mark 49 1 54,
   mark 51 1 47,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 5,mark 17 2 24,
   mark 19 2 22,mark 21 2 17,mark 23 2 34,mark 25 2 24,
   mark 27 2 30,mark 29 2 43,mark 31 2 30,mark 33 2 35,
   mark 35 2 3,mark 17 3 3,pin 225 3 476]
theorem band17 : FiniteCuts19227.Band 17 17 1500 1599 :=
  bands (h:=1600) rows17 [10,11,12,13,14,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63]
    13 297 502 [1527,1557,1589,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows18 : List Row :=
  [mark 41 1 53,mark 43 1 44,mark 45 1 39,mark 47 1 74,
   mark 49 1 54,mark 51 1 47,mark 53 1 82,mark 55 1 51,
   mark 57 1 55,mark 59 1 97,mark 61 1 60,mark 63 1 62,
   mark 65 1 74,mark 27 2 17,mark 29 2 43,mark 31 2 30,
   mark 33 2 35,mark 35 2 43,mark 37 2 42,mark 39 2 43,
   mark 41 2 7,mark 17 3 18,mark 19 3 22,mark 21 3 17,
   mark 23 3 34,mark 25 3 24,mark 27 3 14,pin 225 4 340,
   pin 225 5 5]
theorem band18 : FiniteCuts19227.Band 18 18 1500 1599 :=
  bands (h:=1600) rows18 [11,12,13,14,15,16,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65]
    13 421 378 [1515,1532,1550,1568,1586,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows19 : List Row :=
  [mark 41 1 38,mark 43 1 44,mark 45 1 39,mark 47 1 74,
   mark 49 1 54,mark 51 1 47,mark 53 1 82,mark 55 1 51,
   mark 57 1 55,mark 59 1 97,mark 61 1 60,mark 63 1 62,
   mark 65 1 79,mark 27 2 1,mark 29 2 43,mark 31 2 30,
   mark 33 2 35,mark 35 2 43,mark 37 2 42,mark 39 2 43,
   mark 41 2 22,mark 19 3 22,mark 21 3 17,mark 23 3 34,
   mark 25 3 24,mark 27 3 30,pin 225 4 340]
theorem band19 : FiniteCuts19227.Band 19 19 1500 1599 :=
  bands (h:=1600) rows19 [11,13,14,15,16,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65]
    14 425 374 [1514,1530,1548,1567,1587,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.MinimumWindow

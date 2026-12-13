module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23 : List Row :=
  [mark 45 1 15,mark 47 1 74,mark 49 1 54,mark 51 1 47,
   mark 53 1 82,mark 55 1 51,mark 57 1 55,mark 59 1 97,
   mark 61 1 60,mark 63 1 62,mark 65 1 91,mark 67 1 72,
   mark 69 1 29,mark 33 2 5,mark 35 2 43,mark 37 2 42,
   mark 39 2 43,mark 41 2 60,mark 43 2 44,mark 45 2 24,
   mark 27 3 11,mark 29 3 43,mark 31 3 30,mark 33 3 31,
   mark 23 4 34,mark 25 4 24,mark 27 4 19,pin 225 5 212,
   pin 225 6 15]
theorem band23 : FiniteCuts19227.Band 23 23 1500 1599 :=
  bands (h:=1600) rows23 [13,14,15,16,17,18,19,20,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69]
    17 556 255 [1511,1524,1539,1557,1577,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 45 1 17,mark 47 1 74,mark 49 1 54,mark 51 1 47,
   mark 53 1 82,mark 55 1 51,mark 57 1 55,mark 59 1 97,
   mark 61 1 60,mark 63 1 62,mark 65 1 91,mark 67 1 72,
   mark 69 1 9,mark 35 2 38,mark 37 2 42,mark 39 2 43,
   mark 41 2 60,mark 43 2 44,mark 45 2 22,mark 27 3 11,
   mark 29 3 43,mark 31 3 30,mark 33 3 35,mark 35 3 5,
   mark 23 4 16,mark 25 4 24,mark 27 4 19,mark 23 5 9,
   pin 225 5 207]
theorem band24 : FiniteCuts19227.Band 24 24 1500 1599 :=
  bands (h:=1560) rows24 [14,15,16,17,18,19,20,21,22,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69]
    17 576 232 [1508,1518,1530,1544,1560,1579,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.MinimumWindow

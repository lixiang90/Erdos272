module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25 : List Row :=
  [mark 47 1 48,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 72,mark 69 1 6,
   mark 37 2 29,mark 39 2 43,mark 41 2 60,mark 43 2 44,
   mark 45 2 39,mark 47 2 26,mark 31 3 23,mark 33 3 35,
   mark 35 3 43,mark 37 3 13,mark 27 4 19,mark 29 4 43,
   mark 31 4 7,mark 25 5 20,mark 27 5 11,mark 25 6 4,
   pin 225 6 150]
theorem band25 : FiniteCuts19227.Band 25 25 1500 1599 :=
  bands (h:=1500) rows25 [15,16,17,18,19,20,21,22,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69]
    17 648 176 [1512,1528,1546,1566,1588,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows26 : List Row :=
  [mark 47 1 44,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 72,mark 69 1 51,
   mark 37 2 16,mark 39 2 43,mark 41 2 60,mark 43 2 44,
   mark 45 2 39,mark 47 2 30,mark 31 3 15,mark 33 3 35,
   mark 35 3 43,mark 37 3 27,mark 27 4 8,mark 29 4 43,
   mark 31 4 15,mark 25 5 20,mark 27 5 22,pin 225 6 145]
theorem band26 : FiniteCuts19227.Band 26 26 1500 1599 :=
  bands (h:=1540) rows26 [15,16,17,18,19,20,21,22,23,24,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69]
    18 686 170 [1520,1545,1575,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.MinimumWindow

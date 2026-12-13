module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.RectangleWindow
open MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17 : List Row :=
  [mark 33 1 4,mark 35 1 43,mark 37 1 42,mark 39 1 43,
   mark 41 1 60,mark 43 1 44,mark 45 1 39,mark 47 1 74,
   mark 49 1 54,mark 51 1 47,mark 53 1 82,mark 55 1 51,
   mark 57 1 55,mark 59 1 97,mark 61 1 39,mark 17 2 24,
   mark 19 2 22,mark 21 2 17,mark 23 2 34,mark 25 2 24,
   mark 27 2 30,mark 29 2 43,mark 31 2 30,mark 33 2 32,
   mark 17 3 3,pin 225 3 463]
theorem band17 : FiniteCuts19227.Band 17 17 1460 1499 :=
  bands (h:=1560) rows17 [10,11,12,13,14,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61]
    13 286 492 [1478,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows18 : List Row :=
  [mark 39 1 3,mark 41 1 60,mark 43 1 44,mark 45 1 39,
   mark 47 1 74,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 44,mark 27 2 20,mark 29 2 43,
   mark 31 2 30,mark 33 2 35,mark 35 2 43,mark 37 2 42,
   mark 39 2 40,mark 17 3 18,mark 19 3 22,mark 21 3 17,
   mark 23 3 34,mark 25 3 24,mark 27 3 10,pin 225 4 330,
   pin 225 5 5]
theorem band18 : FiniteCuts19227.Band 18 18 1460 1499 :=
  bands (h:=1560) rows18 [11,12,13,14,15,16,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65]
    13 409 371 [1470,1481,1492,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows19 : List Row :=
  [mark 41 1 48,mark 43 1 44,mark 45 1 39,mark 47 1 74,
   mark 49 1 54,mark 51 1 47,mark 53 1 82,mark 55 1 51,
   mark 57 1 55,mark 59 1 97,mark 61 1 60,mark 63 1 62,
   mark 65 1 49,mark 27 2 4,mark 29 2 43,mark 31 2 30,
   mark 33 2 35,mark 35 2 43,mark 37 2 42,mark 39 2 43,
   mark 41 2 12,mark 19 3 22,mark 21 3 17,mark 23 3 34,
   mark 25 3 24,mark 27 3 26,pin 225 4 330]
theorem band19 : FiniteCuts19227.Band 19 19 1460 1499 :=
  bands (h:=1560) rows19 [11,13,14,15,16,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65]
    14 414 366 [1467,1475,1484,1494,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RectangleWindow

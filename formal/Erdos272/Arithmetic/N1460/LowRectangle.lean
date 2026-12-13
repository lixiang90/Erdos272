module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.RectangleWindow
open MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows12 : List Row :=
  [mark 15 1 37,mark 17 1 26,mark 19 1 22,mark 21 1 17,
   mark 23 1 34,mark 25 1 24,mark 27 1 30,mark 29 1 43,
   mark 31 1 30,mark 33 1 35,mark 35 1 43,mark 37 1 42,
   mark 39 1 43,mark 41 1 60,mark 43 1 44,mark 45 1 39,
   mark 47 1 74,mark 49 1 54,mark 51 1 47,mark 53 1 33,
   pin 225 2 753]
theorem band12 : FiniteCuts19227.Band 12 13 1460 1499 :=
  SpikeWindow.bands (h:=1560) rows12 [7,8,9,10,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53]
    25 755 [1495,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows14 : List Row :=
  [mark 15 1 24,mark 17 1 26,mark 19 1 22,mark 21 1 17,
   mark 23 1 34,mark 25 1 24,mark 27 1 30,mark 29 1 43,
   mark 31 1 30,mark 33 1 35,mark 35 1 43,mark 37 1 42,
   mark 39 1 43,mark 41 1 60,mark 43 1 44,mark 45 1 39,
   mark 47 1 74,mark 49 1 54,mark 51 1 47,mark 53 1 47,
   pin 225 2 739]
theorem band14 : FiniteCuts19227.Band 14 14 1460 1499 :=
  bands (h:=1560) rows14 [9,10,11,12,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53]
    11 35 745 [1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows15 : List Row :=
  [mark 33 1 15,mark 35 1 43,mark 37 1 42,mark 39 1 43,
   mark 41 1 60,mark 43 1 44,mark 45 1 39,mark 47 1 74,
   mark 49 1 54,mark 51 1 47,mark 53 1 82,mark 55 1 51,
   mark 57 1 55,mark 59 1 97,mark 61 1 22,mark 15 2 12,
   mark 17 2 26,mark 19 2 22,mark 21 2 17,mark 23 2 34,
   mark 25 2 24,mark 27 2 30,mark 29 2 43,mark 31 2 30,
   mark 33 2 20,pin 225 3 476,pin 225 4 3]
theorem band15 : FiniteCuts19227.Band 15 15 1460 1499 :=
  bands (h:=1560) rows15 [9,10,11,12,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61]
    11 275 505 [1486,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows16 : List Row :=
  [mark 33 1 20,mark 35 1 43,mark 37 1 42,mark 39 1 43,
   mark 41 1 60,mark 43 1 44,mark 45 1 39,mark 47 1 74,
   mark 49 1 54,mark 51 1 47,mark 53 1 82,mark 55 1 51,
   mark 57 1 55,mark 59 1 97,mark 61 1 24,mark 15 2 7,
   mark 17 2 26,mark 19 2 22,mark 21 2 17,mark 23 2 34,
   mark 25 2 24,mark 27 2 30,mark 29 2 43,mark 31 2 30,
   mark 33 2 15,pin 225 3 477]
theorem band16 : FiniteCuts19227.Band 16 16 1460 1499 :=
  bands (h:=1560) rows16 [10,11,12,13,14,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61]
    12 275 505 [1487,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RectangleWindow

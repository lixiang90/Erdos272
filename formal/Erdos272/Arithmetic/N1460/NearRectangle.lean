module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.RectangleWindow
open MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows27 : List Row :=
  [mark 47 1 49,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 53,mark 37 2 25,
   mark 39 2 43,mark 41 2 60,mark 43 2 44,mark 45 2 39,
   mark 47 2 25,mark 33 3 35,mark 35 3 43,mark 37 3 17,
   mark 29 4 33,mark 31 4 30,mark 27 5 27,mark 29 5 10,
   mark 25 6 1,mark 27 6 3,pin 225 6 115]
theorem band27 : FiniteCuts19227.Band 27 27 1460 1499 :=
  bands (h:=1440) rows27 [16,17,18,19,20,21,22,23,24,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    18 686 137 [1488,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows28 : List Row :=
  [mark 45 1 13,mark 47 1 74,mark 49 1 54,mark 51 1 47,
   mark 53 1 82,mark 55 1 51,mark 57 1 55,mark 59 1 97,
   mark 61 1 60,mark 63 1 62,mark 65 1 44,mark 37 2 24,
   mark 39 2 43,mark 41 2 60,mark 43 2 44,mark 45 2 26,
   mark 31 3 8,mark 33 3 35,mark 35 3 43,mark 37 3 19,
   mark 29 4 18,mark 31 4 22,mark 27 5 10,mark 29 5 25,
   mark 27 6 10,mark 27 7 1,pin 225 6 75]
theorem band28 : FiniteCuts19227.Band 28 29 1460 1499 :=
  bands (h:=1300) rows28 [17,18,19,20,21,22,23,24,25,26,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65]
    18 706 89 [1495,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 47 1 47,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 4,mark 39 2 31,
   mark 41 2 60,mark 43 2 44,mark 45 2 39,mark 47 2 27,
   mark 33 3 2,mark 35 3 43,mark 37 3 42,mark 39 3 12,
   mark 31 4 13,mark 33 4 33,mark 29 5 23,mark 31 5 17,
   mark 29 6 1,mark 29 7 10,pin 225 6 44]
theorem band30 : FiniteCuts19227.Band 30 32 1460 1499 :=
  SpikeWindow.bands (h:=1320) rows30 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    847 52 [1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RectangleWindow

module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.RectangleWindow
open MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows33 : List Row :=
  [mark 49 1 22,mark 51 1 47,mark 53 1 82,mark 55 1 51,
   mark 57 1 55,mark 59 1 97,mark 61 1 60,mark 63 1 62,
   mark 65 1 91,mark 67 1 72,mark 69 1 13,mark 41 2 38,
   mark 43 2 44,mark 45 2 39,mark 47 2 74,mark 49 2 33,
   mark 37 3 15,mark 39 3 43,mark 41 3 23,mark 35 4 31,
   mark 37 4 28,mark 33 5 15,mark 35 5 13,mark 33 6 21,
   mark 31 7 1,pin 225 6 4]
theorem band33 : FiniteCuts19227.Band 33 37 1460 1499 :=
  SpikeWindow.bands (h:=1360) rows33 [19,21,22,23,24,25,26,27,28,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69]
    1245 4 [1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows38 : List Row :=
  [mark 49 1 1,mark 51 1 47,mark 53 1 82,mark 55 1 51,
   mark 57 1 55,mark 59 1 97,mark 61 1 60,mark 63 1 62,
   mark 65 1 91,mark 67 1 72,mark 69 1 83,mark 71 1 13,
   mark 41 2 2,mark 43 2 44,mark 45 2 39,mark 47 2 74,
   mark 49 2 53,mark 37 3 4,mark 39 3 43,mark 41 3 58,
   mark 37 4 32]
theorem band38 : FiniteCuts19227.Band 38 44 1460 1499 :=
  SpikeWindow.bands (h:=1440) rows38 [25,30,32,33,34,35,36,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71]
    1439 0 [1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [mark 49 1 34,mark 51 1 47,mark 53 1 82,mark 55 1 51,
   mark 57 1 55,mark 59 1 97,mark 61 1 60,mark 63 1 62,
   mark 65 1 91,mark 67 1 28,mark 45 2 39,mark 47 2 74,
   mark 49 2 20]
theorem band45 : FiniteCuts19227.Band 45 113 1460 1499 :=
  SpikeWindow.bands (h:=1300) rows45 [34,41,42,43,45,47,49,51,53,55,57,59,61,63,65,67]
    1300 0 [1470,1485,1499]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.RectangleWindow

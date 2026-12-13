module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows33 : List Row :=
  [mark 49 1 8,mark 51 1 47,mark 53 1 82,mark 55 1 51,
   mark 57 1 55,mark 59 1 97,mark 61 1 60,mark 63 1 62,
   mark 65 1 91,mark 67 1 72,mark 69 1 50,mark 41 2 31,
   mark 43 2 44,mark 45 2 39,mark 47 2 74,mark 49 2 47,
   mark 37 3 11,mark 39 3 43,mark 41 3 30,mark 35 4 29,
   mark 37 4 32,mark 33 5 14,mark 35 5 15,mark 33 6 22,
   mark 31 7 5,pin 225 6 7]
theorem band33 : FiniteCuts19227.Band 33 37 1500 1599 :=
  SpikeWindow.bands (h:=1400) rows33 [19,21,22,23,24,25,26,27,28,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69]
    1198 8 [1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows38 : List Row :=
  [mark 51 1 18,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 62,mark 65 1 91,
   mark 67 1 72,mark 69 1 83,mark 71 1 73,mark 43 2 26,
   mark 45 2 39,mark 47 2 74,mark 49 2 54,mark 51 2 29,
   mark 39 3 32,mark 41 3 60,mark 43 3 18,mark 37 4 36,
   mark 39 4 11]
theorem band38 : FiniteCuts19227.Band 38 44 1500 1599 :=
  SpikeWindow.bands (h:=1500) rows38 [25,30,32,33,34,35,36,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71]
    1499 0 [1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [mark 51 1 31,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 62,mark 65 1 91,
   mark 67 1 72,mark 69 1 56,mark 45 2 39,mark 47 2 74,
   mark 49 2 54,mark 51 2 16]
theorem band45 : FiniteCuts19227.Band 45 113 1500 1599 :=
  SpikeWindow.bands (h:=1400) rows45 [34,40,42,43,45,47,49,51,53,55,57,59,61,63,65,67,69]
    1400 0 [1520,1550,1592,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.MinimumWindow

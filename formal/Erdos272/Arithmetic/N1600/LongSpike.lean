module

public import Erdos272.Certificates.N1600.SpikeBands

@[expose] public section
namespace JSP233.SpikeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows33 : List Row :=
  [mark 51 1 32,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 62,mark 65 1 91,
   mark 67 1 72,mark 69 1 83,mark 71 1 17,mark 41 2 16,
   mark 43 2 44,mark 45 2 39,mark 47 2 74,mark 49 2 54,
   mark 51 2 16,mark 37 3 1,mark 39 3 43,mark 41 3 45,
   mark 35 4 21,mark 37 4 42,mark 33 5 8,mark 35 5 23,
   mark 33 6 23,mark 33 7 6,mark 31 8 7,pin 225 6 7]
theorem band33 : FiniteCuts19227.Band 33 37 1600 1699 :=
  bands (h:=1450) rows33 [19,20,21,22,23,24,25,26,27,28,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71]
    1248 8 [1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows38 : List Row :=
  [mark 53 1 65,mark 55 1 51,mark 57 1 55,mark 59 1 97,
   mark 61 1 60,mark 63 1 62,mark 65 1 91,mark 67 1 72,
   mark 69 1 83,mark 71 1 92,mark 73 1 51,mark 43 2 3,
   mark 45 2 39,mark 47 2 74,mark 49 2 54,mark 51 2 47,
   mark 53 2 17,mark 39 3 15,mark 41 3 60,mark 43 3 42,
   mark 37 4 31,mark 39 4 29,mark 37 5 5]
theorem band38 : FiniteCuts19227.Band 38 44 1600 1699 :=
  bands (h:=1570) rows38 [25,29,32,33,34,35,36,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71,73]
    1569 0 [1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows45 : List Row :=
  [mark 51 1 6,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 62,mark 65 1 91,
   mark 67 1 72,mark 69 1 83,mark 71 1 23,mark 45 2 39,
   mark 47 2 74,mark 49 2 54,mark 51 2 41]
theorem band45 : FiniteCuts19227.Band 45 113 1600 1699 :=
  bands (h:=1450) rows45 [34,40,41,42,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71]
    1450 0 [1657,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SpikeWindow

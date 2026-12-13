module

public import Erdos272.Certificates.N1600.SpikeBands

@[expose] public section
namespace JSP233.SpikeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25 : List Row :=
  [mark 47 1 2,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 72,mark 69 1 83,
   mark 71 1 44,mark 37 2 8,mark 39 2 43,mark 41 2 60,
   mark 43 2 44,mark 45 2 39,mark 47 2 72,mark 31 3 15,
   mark 33 3 35,mark 35 3 43,mark 37 3 34,mark 27 4 18,
   mark 29 4 43,mark 31 4 16,mark 25 5 24,mark 27 5 12,
   pin 225 6 179]
theorem band25 : FiniteCuts19227.Band 25 25 1600 1699 :=
  bands (h:=1650) rows25 [15,16,17,18,19,20,21,22,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71]
    683 208 [1604,1610,1618,1627,1638,1650,1664,1680,1698,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows26 : List Row :=
  [mark 47 1 24,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 72,mark 69 1 83,
   mark 71 1 18,mark 37 2 6,mark 39 2 43,mark 41 2 60,
   mark 43 2 44,mark 45 2 39,mark 47 2 50,mark 31 3 10,
   mark 33 3 35,mark 35 3 43,mark 37 3 37,mark 27 4 6,
   mark 29 4 43,mark 31 4 20,mark 25 5 20,mark 27 5 24,
   pin 225 6 155]
theorem band26 : FiniteCuts19227.Band 26 26 1600 1699 :=
  bands (h:=1600) rows26 [15,16,17,18,19,20,21,22,23,24,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71]
    706 180 [1608,1620,1635,1652,1672,1694,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SpikeWindow

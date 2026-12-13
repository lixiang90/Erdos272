module

public import Erdos272.Certificates.N1600.SpikeBands

@[expose] public section
namespace JSP233.SpikeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23 : List Row :=
  [mark 47 1 56,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 72,mark 69 1 83,
   mark 71 1 34,mark 35 2 33,mark 37 2 42,mark 39 2 43,
   mark 41 2 60,mark 43 2 44,mark 45 2 39,mark 47 2 18,
   mark 27 3 6,mark 29 3 43,mark 31 3 30,mark 33 3 35,
   mark 35 3 10,mark 23 4 34,mark 25 4 24,mark 27 4 25,
   pin 225 5 234,pin 225 6 15]
theorem band23 : FiniteCuts19227.Band 23 23 1600 1699 :=
  bands (h:=1710) rows23 [13,14,15,16,17,18,19,20,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71]
    585 277 [1607,1616,1627,1639,1654,1672,1692,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows24 : List Row :=
  [mark 47 1 49,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 72,mark 69 1 83,
   mark 71 1 38,mark 35 2 20,mark 37 2 42,mark 39 2 43,
   mark 41 2 60,mark 43 2 44,mark 45 2 39,mark 47 2 25,
   mark 27 3 4,mark 29 3 43,mark 31 3 30,mark 33 3 35,
   mark 35 3 24,mark 23 4 16,mark 25 4 24,mark 27 4 26,
   mark 23 5 9,pin 225 5 235]
theorem band24 : FiniteCuts19227.Band 24 24 1600 1699 :=
  bands (h:=1700) rows24 [14,15,16,17,18,19,20,21,22,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71]
    609 262 [1602,1606,1611,1617,1624,1632,1640,1651,1664,1680,1698,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SpikeWindow

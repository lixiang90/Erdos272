module

public import Erdos272.Certificates.N1600.SpikeBands

@[expose] public section
namespace JSP233.SpikeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20 : List Row :=
  [mark 43 1 27,mark 45 1 39,mark 47 1 74,mark 49 1 54,
   mark 51 1 47,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 62,mark 65 1 91,
   mark 67 1 72,mark 69 1 42,mark 31 2 27,mark 33 2 35,
   mark 35 2 43,mark 37 2 42,mark 39 2 43,mark 41 2 60,
   mark 43 2 18,mark 23 3 34,mark 25 3 24,mark 27 3 30,
   mark 29 3 43,mark 31 3 4,mark 19 4 19,mark 21 4 17,
   pin 225 4 213,pin 225 5 112]
theorem band20 : FiniteCuts19227.Band 20 20 1600 1699 :=
  bands (h:=1710) rows20 [12,13,14,15,16,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69]
    496 357 [1613,1628,1644,1662,1680,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows21 : List Row :=
  [mark 47 1 74,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 72,mark 69 1 83,
   mark 71 1 8,mark 33 2 11,mark 35 2 43,mark 37 2 42,
   mark 39 2 43,mark 41 2 60,mark 43 2 44,mark 45 2 39,
   mark 27 3 28,mark 29 3 43,mark 31 3 30,mark 33 3 24,
   mark 21 4 17,mark 23 4 34,mark 25 4 24,mark 27 4 3,
   pin 225 5 275]
theorem band21 : FiniteCuts19227.Band 21 21 1600 1699 :=
  bands (h:=1710) rows21 [13,14,15,16,17,18,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71]
    549 305 [1614,1631,1649,1668,1689,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows22 : List Row :=
  [mark 45 1 5,mark 47 1 74,mark 49 1 54,mark 51 1 47,
   mark 53 1 82,mark 55 1 51,mark 57 1 55,mark 59 1 97,
   mark 61 1 60,mark 63 1 62,mark 65 1 91,mark 67 1 72,
   mark 69 1 83,mark 71 1 16,mark 35 2 43,mark 37 2 42,
   mark 39 2 43,mark 41 2 60,mark 43 2 44,mark 45 2 34,
   mark 25 3 2,mark 27 3 30,mark 29 3 43,mark 31 3 30,
   mark 33 3 35,mark 21 4 11,mark 23 4 34,mark 25 4 23,
   pin 225 5 267]
theorem band22 : FiniteCuts19227.Band 22 22 1600 1699 :=
  bands (h:=1710) rows22 [13,15,16,17,18,19,20,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71]
    558 296 [1610,1622,1638,1656,1677,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SpikeWindow

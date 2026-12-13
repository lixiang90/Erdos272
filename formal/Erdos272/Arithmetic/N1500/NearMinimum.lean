module

public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.MinimumWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows27 : List Row :=
  [mark 47 1 48,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 53,mark 37 2 24,
   mark 39 2 43,mark 41 2 60,mark 43 2 44,mark 45 2 39,
   mark 47 2 26,mark 33 3 34,mark 35 3 43,mark 37 3 18,
   mark 29 4 32,mark 31 4 30,mark 33 4 1,mark 27 5 26,
   mark 29 5 11,mark 27 6 4,pin 225 6 115]
theorem band27 : FiniteCuts19227.Band 27 27 1500 1599 :=
  bands (h:=1440) rows27 [16,17,18,19,20,21,22,23,24,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    18 690 135 [1535,1575,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows28 : List Row :=
  [mark 47 1 37,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 72,mark 69 1 6,
   mark 39 2 42,mark 41 2 60,mark 43 2 44,mark 45 2 39,
   mark 47 2 37,mark 33 3 31,mark 35 3 43,mark 37 3 42,
   mark 39 3 2,mark 29 4 13,mark 31 4 30,mark 33 4 5,
   mark 27 5 10,mark 29 5 30,mark 27 6 10,mark 27 7 1,
   pin 225 6 100]
theorem band28 : FiniteCuts19227.Band 28 29 1500 1599 :=
  bands (h:=1450) rows28 [17,18,19,20,21,22,23,24,25,26,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69]
    19 731 118 [1532,1570,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows30 : List Row :=
  [mark 47 1 21,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 51,mark 57 1 55,mark 59 1 97,mark 61 1 60,
   mark 63 1 62,mark 65 1 91,mark 67 1 71,mark 39 2 18,
   mark 41 2 60,mark 43 2 44,mark 45 2 39,mark 47 2 54,
   mark 35 3 39,mark 37 3 42,mark 39 3 26,mark 31 4 11,
   mark 33 4 35,mark 35 4 5,mark 29 5 23,mark 31 5 20,
   mark 29 6 1,mark 29 7 10,pin 225 6 58]
theorem band30 : FiniteCuts19227.Band 30 32 1500 1599 :=
  SpikeWindow.bands (h:=1400) rows30 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    846 68 [1544,1595,1599]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.MinimumWindow

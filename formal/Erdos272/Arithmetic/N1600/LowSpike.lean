module

public import Erdos272.Certificates.N1600.SpikeBands

@[expose] public section
namespace JSP233.SpikeWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows12 : List Row :=
  [mark 15 1 37,mark 17 1 26,mark 19 1 22,mark 21 1 17,
   mark 23 1 34,mark 25 1 24,mark 27 1 30,mark 29 1 43,
   mark 31 1 30,mark 33 1 35,mark 35 1 43,mark 37 1 42,
   mark 39 1 43,mark 41 1 60,mark 43 1 44,mark 45 1 39,
   mark 47 1 74,mark 49 1 54,mark 51 1 47,mark 53 1 82,
   mark 55 1 26,pin 225 2 828]
theorem band12 : FiniteCuts19227.Band 12 14 1600 1699 :=
  bands (h:=1710) rows12 [7,8,9,10,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55]
    28 827 [1626,1652,1678,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows15 : List Row :=
  [mark 35 1 33,mark 37 1 42,mark 39 1 43,mark 41 1 60,
   mark 43 1 44,mark 45 1 39,mark 47 1 74,mark 49 1 54,
   mark 51 1 47,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 62,mark 15 2 12,
   mark 17 2 26,mark 19 2 22,mark 21 2 17,mark 23 2 34,
   mark 25 2 24,mark 27 2 30,mark 29 2 43,mark 31 2 30,
   mark 33 2 35,mark 35 2 10,pin 225 3 526,pin 225 4 3]
theorem band15 : FiniteCuts19227.Band 15 16 1600 1699 :=
  bands (h:=1710) rows15 [9,10,11,12,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63]
    303 552 [1619,1638,1656,1674,1692,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows17 : List Row :=
  [mark 35 1 22,mark 37 1 42,mark 39 1 43,mark 41 1 60,
   mark 43 1 44,mark 45 1 39,mark 47 1 74,mark 49 1 54,
   mark 51 1 47,mark 53 1 82,mark 55 1 51,mark 57 1 55,
   mark 59 1 97,mark 61 1 60,mark 63 1 62,mark 65 1 17,
   mark 17 2 24,mark 19 2 22,mark 21 2 17,mark 23 2 34,
   mark 25 2 24,mark 27 2 30,mark 29 2 43,mark 31 2 30,
   mark 33 2 35,mark 35 2 22,mark 17 3 3,pin 225 3 513]
theorem band17 : FiniteCuts19227.Band 17 18 1600 1699 :=
  bands (h:=1710) rows17 [10,11,12,13,14,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65]
    313 540 [1604,1610,1616,1622,1629,1636,1644,1652,1661,1670,1680,1690,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows19 : List Row :=
  [mark 41 1 11,mark 43 1 44,mark 45 1 39,mark 47 1 74,
   mark 49 1 54,mark 51 1 47,mark 53 1 82,mark 55 1 51,
   mark 57 1 55,mark 59 1 97,mark 61 1 60,mark 63 1 62,
   mark 65 1 91,mark 67 1 71,mark 29 2 35,mark 31 2 30,
   mark 33 2 35,mark 35 2 43,mark 37 2 42,mark 39 2 43,
   mark 41 2 50,mark 19 3 22,mark 21 3 17,mark 23 3 34,
   mark 25 3 24,mark 27 3 30,mark 29 3 9,pin 225 4 368]
theorem band19 : FiniteCuts19227.Band 19 19 1600 1699 :=
  bands (h:=1710) rows19 [11,13,14,15,16,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67]
    452 401 [1620,1644,1670,1698,1699]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end JSP233.SpikeWindow

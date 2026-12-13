module

public import Erdos272.Certificates.N1420.FusionBands
public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.FusionWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows30 : List Row :=
  [mark 46 1 18,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,mark 64 1 32,mark 65 1 5,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 43,mark 44 2 18,mark 45 2 21,mark 46 2 4,
   mark 33 3 8,mark 34 3 15,mark 35 3 28,mark 36 3 6,
   mark 37 3 36,mark 38 3 1,mark 31 4 16,mark 32 4 16,
   mark 33 4 12,mark 29 5 23,mark 31 5 15,mark 29 6 1,
   mark 29 7 10,pin 225 6 33]
theorem band30 : FiniteCuts19227.Band 30 32 1420 1459 :=
  SpikeWindow.bands (h:=1250) rows30 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    845 39 [1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows33 : List Row :=
  [mark 49 1 40,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 41,mark 40 2 1,mark 41 2 48,
   mark 42 2 1,mark 43 2 43,mark 44 2 18,mark 45 2 21,
   mark 46 2 21,mark 47 2 53,mark 48 2 8,mark 49 2 7,
   mark 37 3 23,mark 38 3 17,mark 39 3 26,mark 40 3 12,
   mark 34 4 9,mark 35 4 28,mark 36 4 6,mark 37 4 14,
   mark 33 5 19,mark 34 5 7,mark 32 6 16,mark 33 6 1,
   pin 225 6 3]
theorem band33 : FiniteCuts19227.Band 33 37 1420 1459 :=
  SpikeWindow.bands (h:=1320) rows33 [19,21,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    1231 3 [1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows38 : List Row :=
  [mark 49 1 21,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 67,mark 68 1 30,mark 69 1 26,
   mark 41 2 16,mark 42 2 1,mark 43 2 43,mark 44 2 18,
   mark 45 2 21,mark 46 2 21,mark 47 2 53,mark 48 2 8,
   mark 49 2 25,mark 37 3 14,mark 38 3 17,mark 39 3 26,
   mark 40 3 12,mark 41 3 33,mark 37 4 22]
theorem band38 : FiniteCuts19227.Band 38 44 1420 1459 :=
  SpikeWindow.bands (h:=1400) rows38 [25,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    1399 0 [1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows45 : List Row :=
  [mark 47 1 5,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 32,mark 65 1 37,mark 44 2 18,mark 45 2 21,
   mark 46 2 21,mark 47 2 48]
theorem band45 : FiniteCuts19227.Band 45 100 1420 1459 :=
  SpikeWindow.bands (h:=1250) rows45 [35,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    1250 0 [1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows101 : List Row :=
  []
theorem band101 : FiniteCuts19227.Band 101 119 1420 1439 :=
  SpikeWindow.bands (h:=1180) rows101 [95]
    1180 0 [1428,1439]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rowsWide : List Row :=
  []
theorem bandWide : FiniteCuts19227.Band 101 121 1440 1459 :=
  SpikeWindow.bands (h:=1180) rowsWide [95]
    1180 0 [1447,1458,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.FusionWindow

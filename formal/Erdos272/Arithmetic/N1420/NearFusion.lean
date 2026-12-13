module

public import Erdos272.Certificates.N1420.FusionBands
public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.FusionWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25 : List Row :=
  [mark 47 1 52,mark 48 1 8,mark 49 1 46,mark 51 1 32,
   mark 52 1 22,mark 54 1 9,mark 56 1 20,mark 58 1 27,
   mark 59 1 9,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 32,mark 65 1 59,mark 66 1 5,mark 67 1 65,
   mark 41 2 6,mark 42 2 1,mark 43 2 43,mark 44 2 18,
   mark 45 2 21,mark 46 2 21,mark 47 2 2,mark 31 3 24,
   mark 32 3 16,mark 33 3 19,mark 34 3 15,mark 35 3 28,
   mark 36 3 6,mark 37 3 6,mark 26 4 1,mark 27 4 19,
   mark 28 4 10,mark 29 4 33,mark 31 4 7,mark 25 5 20,
   mark 26 5 11,mark 24 6 4,pin 225 6 149]
private def layer25 : List Row :=
  [mark 50 1 15,mark 53 1 60,mark 55 1 42,mark 57 1 35,
   mark 59 1 62,mark 37 2 31,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 43]
theorem band25 : FiniteCuts19227.Band 25 25 1420 1459 :=
  bands (h:=1490) rows25 layer25 [15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    22 16 16 351 178 [1425,1431,1440,1449,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 41 [15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40] [41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows26 : List Row :=
  [mark 45 1 17,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 2,mark 36 2 3,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 43,mark 44 2 18,mark 45 2 5,
   mark 31 3 27,mark 32 3 16,mark 33 3 19,mark 34 3 15,
   mark 35 3 28,mark 36 3 3,mark 27 4 13,mark 28 4 10,
   mark 29 4 33,mark 31 4 4,mark 25 5 20,mark 26 5 11,
   mark 27 5 7,pin 225 6 122]
theorem band26 : FiniteCuts19227.Band 26 26 1420 1459 :=
  MinimumWindow.bands (h:=1400) rows26 [15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    17 639 146 [1428,1440,1452,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows27 : List Row :=
  [mark 45 1 14,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 12,
   mark 35 2 2,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 43,mark 44 2 18,mark 45 2 7,mark 31 3 9,
   mark 32 3 16,mark 33 3 19,mark 34 3 15,mark 35 3 26,
   mark 28 4 3,mark 29 4 33,mark 31 4 21,mark 26 5 7,
   mark 27 5 19,mark 28 5 7,mark 26 6 4,pin 225 6 95]
theorem band27 : FiniteCuts19227.Band 27 27 1420 1459 :=
  MinimumWindow.bands (h:=1320) rows27 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    17 654 113 [1447,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows28 : List Row :=
  [mark 44 1 9,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 63 1 33,mark 64 1 3,
   mark 37 2 32,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 48,mark 42 2 1,mark 43 2 43,mark 44 2 10,
   mark 31 3 13,mark 32 3 16,mark 33 3 19,mark 34 3 15,
   mark 35 3 28,mark 36 3 6,mark 37 3 4,mark 29 4 20,
   mark 31 4 18,mark 27 5 10,mark 28 5 10,mark 29 5 14,
   mark 27 6 10,mark 27 7 1,pin 225 6 67]
theorem band28 : FiniteCuts19227.Band 28 29 1420 1459 :=
  MinimumWindow.bands (h:=1250) rows28 [17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    17 694 80 [1452,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.FusionWindow

module

public import Erdos272.Certificates.N1420.FusionBands
public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.FusionWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21 : List Row :=
  [mark 44 1 18,mark 46 1 21,mark 48 1 8,mark 49 1 46,
   mark 51 1 32,mark 53 1 60,mark 55 1 35,mark 56 1 20,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 64 1 32,
   mark 65 1 59,mark 31 2 2,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 25,mark 25 3 7,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 29,
   mark 20 4 6,mark 21 4 11,mark 22 4 9,mark 23 4 25,
   mark 24 4 4,mark 25 4 13,pin 225 5 237]
private def layer21 : List Row :=
  [mark 43 1 18,mark 45 1 21,mark 47 1 53,mark 50 1 15,
   mark 52 1 22,mark 54 1 9,mark 55 1 8,mark 57 1 35,
   mark 62 1 29,mark 63 1 33,mark 66 1 5,mark 67 1 6]
theorem band21 : FiniteCuts19227.Band 21 21 1420 1459 :=
  bands (h:=1520) rows21 layer21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    18 14 16 237 269 [1423,1428,1432,1438,1443,1449,1456,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 40 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39] [40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows22 : List Row :=
  [mark 44 1 18,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 53 1 60,mark 54 1 9,mark 56 1 20,mark 58 1 27,
   mark 59 1 70,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 20,mark 67 1 14,mark 37 2 33,mark 38 2 17,
   mark 25 3 11,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 33,mark 31 3 30,mark 32 3 10,mark 21 4 11,
   mark 22 4 9,mark 23 4 25,mark 24 4 4,mark 25 4 9,
   pin 225 5 229]
private def layer22 : List Row :=
  [mark 43 1 23,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 51 1 32,mark 52 1 22,mark 55 1 42,mark 57 1 35,
   mark 64 1 13,mark 65 1 59,mark 66 1 5,mark 32 2 7,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 4,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 20]
theorem band22 : FiniteCuts19227.Band 22 22 1420 1459 :=
  bands (h:=1520) rows22 layer22 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    20 15 15 176 260 [1421,1423,1425,1428,1431,1435,1440,1444,1449,1455,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 40 [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39] [40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.FusionWindow

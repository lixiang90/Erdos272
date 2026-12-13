module

public import Erdos272.Certificates.N1420.FusionBands
public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.FusionWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23 : List Row :=
  [mark 44 1 18,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,mark 65 1 27,mark 66 1 5,mark 34 2 4,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 43,mark 27 3 15,mark 28 3 10,mark 29 3 33,
   mark 31 3 30,mark 32 3 16,mark 33 3 4,mark 22 4 9,
   mark 23 4 25,mark 24 4 4,mark 25 4 20,mark 26 4 11,
   mark 27 4 4,pin 225 5 196,pin 225 6 15]
private def layer23 : List Row :=
  [mark 45 1 21,mark 49 1 46,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 64 1 32,mark 65 1 33,
   mark 67 1 32,mark 33 2 16,mark 34 2 12]
theorem band23 : FiniteCuts19227.Band 23 23 1420 1459 :=
  bands (h:=1520) rows23 layer23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    20 15 15 224 241 [1422,1425,1429,1434,1440,1446,1453,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 40 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39] [40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows24 : List Row :=
  [mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 53 1 55,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 59 1 70,mark 62 1 29,
   mark 63 1 33,mark 65 1 59,mark 66 1 5,mark 33 2 1,
   mark 35 2 17,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 43,mark 44 2 10,mark 27 3 13,mark 28 3 10,
   mark 29 3 33,mark 31 3 30,mark 32 3 16,mark 33 3 19,
   mark 23 4 16,mark 24 4 4,mark 25 4 20,mark 26 4 11,
   mark 27 4 6,mark 23 5 9,pin 225 5 199]
private def layer24 : List Row :=
  [mark 44 1 8,mark 45 1 21,mark 51 1 32,mark 52 1 22,
   mark 53 1 6,mark 58 1 27,mark 61 1 60,mark 64 1 32,
   mark 67 1 44,mark 34 2 15,mark 35 2 12]
theorem band24 : FiniteCuts19227.Band 24 24 1420 1459 :=
  bands (h:=1520) rows24 layer24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    21 16 16 281 227 [1422,1425,1428,1432,1437,1442,1449,1457,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 40 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39] [40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.FusionWindow

module

public import Erdos272.Certificates.N1420.FusionBands
public import Erdos272.Certificates.N1500.MinimumBands

@[expose] public section
namespace JSP233.FusionWindow
open RowWindow (Row)
open RowWindow.Row
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20 : List Row :=
  [mark 43 1 36,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 64 1 32,mark 66 1 4,mark 31 2 10,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 48,mark 42 2 1,mark 43 2 2,
   mark 23 3 1,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 21,
   mark 19 4 19,mark 20 4 6,mark 21 4 11,mark 22 4 9,
   mark 23 4 24,pin 225 5 244]
private def layer20 : List Row :=
  [mark 43 1 6,mark 49 1 46,mark 62 1 29,mark 63 1 33,
   mark 65 1 59]
theorem band20 : FiniteCuts19227.Band 20 20 1420 1459 :=
  bands (h:=1520) rows20 layer20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66]
    18 12 15 312 276 [1420,1421,1422,1424,1425,1426,1428,1429,1430,1431,1432,1434,1436,1439,1440,1441,1443,1445,1448,1451,1454,1457,1459]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 39 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38] [39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66] <;> decide +kernel) (by decide +kernel)
    (by apply splitFees 1432 [1420,1421,1422,1424,1425,1426,1428,1429,1430,1431,1432] [1434,1436,1439,1440,1441,1443,1445,1448,1451,1454,1457,1459] <;> decide +kernel)

end JSP233.FusionWindow

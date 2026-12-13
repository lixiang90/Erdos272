module

public import Erdos272.Certificates.N1360.Width1360Bands

@[expose] public section
namespace JSP233.Width1360Window
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25 : List Row :=
  [mark 44 1 3,mark 46 1 15,mark 47 1 53,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 59 1 70,mark 63 1 33,mark 64 1 32,mark 65 1 12,
   mark 40 2 4,mark 41 2 48,mark 42 2 1,mark 43 2 43,
   mark 44 2 15,mark 29 3 6,mark 31 3 30,mark 32 3 16,
   mark 33 3 19,mark 34 3 15,mark 35 3 16,mark 26 4 5,
   mark 27 4 19,mark 28 4 10,mark 29 4 28,mark 25 5 20,
   mark 26 5 6,mark 24 6 4,pin 225 6 125]
private def layer25 : List Row :=
  [mark 45 1 21,mark 46 1 7,mark 48 1 8,mark 58 1 27,
   mark 61 1 60,mark 62 1 29,mark 35 2 12,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 9]
theorem band25 : FiniteCuts19227.Band 25 25 1360 1419 :=
  bands (h:=1350) rows25 layer25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    22 15 18 375 150 [1362,1365,1368,1371,1375,1379,1383,1387,1391,1395,1400,1404,1408,1412,1416,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 51 [36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by apply splitFees 1387 [1362,1365,1368,1371,1375,1379,1383,1387] [1391,1395,1400,1404,1408,1412,1416,1419] <;> decide +kernel)

private def rows26 : List Row :=
  [mark 43 1 11,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 14,mark 35 2 14,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 32,mark 29 3 5,mark 31 3 30,
   mark 32 3 16,mark 33 3 19,mark 34 3 15,mark 35 3 15,
   mark 27 4 16,mark 28 4 10,mark 29 4 28,mark 25 5 20,
   mark 26 5 11,mark 27 5 3,pin 225 6 105]
theorem band26 : FiniteCuts19227.Band 26 26 1360 1419 :=
  bands (h:=1300) rows26 [] [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    26 16 19 614 126 [1365,1371,1377,1384,1391,1398,1405,1412,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 40 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39] [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel) (by decide +kernel)
    (by apply splitFees 1384 [1365,1371,1377,1384] [1391,1398,1405,1412,1419] <;> decide +kernel)

private def rows27 : List Row :=
  [mark 45 1 4,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 37,
   mark 36 2 3,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 48,mark 42 2 1,mark 43 2 43,
   mark 44 2 18,mark 45 2 17,mark 31 3 7,mark 32 3 16,
   mark 33 3 19,mark 34 3 15,mark 35 3 28,mark 36 3 3,
   mark 28 4 2,mark 29 4 33,mark 31 4 24,mark 26 5 7,
   mark 27 5 19,mark 28 5 8,mark 26 6 4,pin 225 6 100]
theorem band27 : FiniteCuts19227.Band 27 27 1360 1419 :=
  bands (h:=1350) rows27 [] [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    27 16 20 659 120 [1369,1380,1391,1403,1415,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 41 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40] [41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows28 : List Row :=
  [mark 45 1 13,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 12,
   mark 37 2 24,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 48,mark 42 2 1,mark 43 2 43,mark 44 2 18,
   mark 45 2 8,mark 31 3 8,mark 32 3 16,mark 33 3 19,
   mark 34 3 15,mark 35 3 28,mark 36 3 6,mark 37 3 13,
   mark 29 4 18,mark 31 4 22,mark 27 5 10,mark 28 5 10,
   mark 29 5 15,mark 27 6 10,mark 27 7 1,pin 225 6 75]
theorem band28 : FiniteCuts19227.Band 28 29 1360 1419 :=
  bands (h:=1300) rows28 [] [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    28 16 21 703 90 [1371,1384,1397,1410,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 41 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40] [41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.Width1360Window

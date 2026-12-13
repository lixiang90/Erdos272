module

public import Erdos272.Certificates.N1360.Width1360Bands

@[expose] public section
namespace JSP233.Width1360Window
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21 : List Row :=
  [mark 46 1 21,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 52 1 22,mark 54 1 9,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 64 1 19,mark 65 1 59,mark 66 1 5,mark 67 1 67,
   mark 68 1 3,mark 32 2 7,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 43,mark 44 2 6,mark 25 3 3,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 30,
   mark 32 3 10,mark 20 4 6,mark 21 4 11,mark 22 4 9,
   mark 23 4 25,mark 24 4 4,mark 25 4 17,pin 225 5 253]
private def layer21 : List Row :=
  [mark 44 1 12,mark 45 1 21,mark 47 1 53,mark 51 1 32,
   mark 53 1 60,mark 55 1 42,mark 63 1 33,mark 64 1 14]
theorem band21 : FiniteCuts19227.Band 21 21 1360 1419 :=
  bands (h:=1600) rows21 layer21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68]
    18 14 16 244 288 [1360,1362,1364,1366,1368,1370,1372,1374,1376,1379,1382,1385,1388,1392,1395,1399,1403,1407,1411,1416,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] (by decide +kernel) (by apply splitCells 51 [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] <;> decide +kernel)) (by decide +kernel)
    (by exact splitFees 1379 [1360,1362,1364,1366,1368,1370,1372,1374,1376,1379] [1382,1385,1388,1392,1395,1399,1403,1407,1411,1416,1419] (by apply splitFees 1368 [1360,1362,1364,1366,1368] [1370,1372,1374,1376,1379] <;> decide +kernel) (by apply splitFees 1395 [1382,1385,1388,1392,1395] [1399,1403,1407,1411,1416,1419] <;> decide +kernel))

private def rows22 : List Row :=
  [mark 43 1 3,mark 45 1 21,mark 46 1 21,mark 47 1 19,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 59 1 70,mark 67 1 60,mark 36 2 6,mark 37 2 27,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 41,mark 25 3 4,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 30,
   mark 32 3 16,mark 33 3 6,mark 21 4 6,mark 22 4 9,
   mark 23 4 25,mark 24 4 4,mark 25 4 17,mark 21 5 6,
   pin 225 5 234]
private def layer22 : List Row :=
  [mark 44 1 18,mark 47 1 35,mark 53 1 60,mark 57 1 35,
   mark 58 1 27,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 32,mark 65 1 59,mark 66 1 5,mark 33 2 14,
   mark 34 2 15,mark 35 2 28,mark 37 2 10]
theorem band22 : FiniteCuts19227.Band 22 22 1360 1419 :=
  bands (h:=1570) rows22 layer22 [13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    19 14 16 121 267 [1360,1361,1362,1363,1364,1365,1366,1368,1369,1370,1372,1374,1376,1378,1380,1382,1384,1386,1388,1391,1394,1397,1400,1404,1408,1412,1416,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 52 [36,37,38,39,40,41,43,44,45,46,47,48,49,50,51] [52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by exact splitFees 1378 [1360,1361,1362,1363,1364,1365,1366,1368,1369,1370,1372,1374,1376,1378] [1380,1382,1384,1386,1388,1391,1394,1397,1400,1404,1408,1412,1416,1419] (by apply splitFees 1366 [1360,1361,1362,1363,1364,1365,1366] [1368,1369,1370,1372,1374,1376,1378] <;> decide +kernel) (by apply splitFees 1394 [1380,1382,1384,1386,1388,1391,1394] [1397,1400,1404,1408,1412,1416,1419] <;> decide +kernel))

end JSP233.Width1360Window

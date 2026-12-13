module

public import Erdos272.Certificates.N1360.Width1360Bands

@[expose] public section
namespace JSP233.Width1360Window
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23 : List Row :=
  [mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 63 1 33,mark 64 1 22,mark 66 1 5,
   mark 34 2 8,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 37,mark 27 3 16,mark 28 3 10,
   mark 29 3 33,mark 31 3 30,mark 32 3 16,mark 33 3 1,
   mark 22 4 9,mark 23 4 25,mark 24 4 4,mark 25 4 20,
   mark 26 4 11,mark 27 4 3,pin 225 5 192,pin 225 6 15]
private def layer23 : List Row :=
  [mark 43 1 6,mark 49 1 46,mark 55 1 42,mark 56 1 20,
   mark 61 1 60,mark 62 1 29,mark 64 1 11,mark 65 1 59,
   mark 67 1 16,mark 33 2 18,mark 34 2 8]
theorem band23 : FiniteCuts19227.Band 23 23 1360 1419 :=
  bands (h:=1500) rows23 layer23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    20 14 17 226 237 [1360,1361,1362,1364,1365,1367,1368,1369,1371,1373,1375,1377,1380,1383,1386,1389,1392,1395,1399,1403,1407,1411,1416,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 51 [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by exact splitFees 1377 [1360,1361,1362,1364,1365,1367,1368,1369,1371,1373,1375,1377] [1380,1383,1386,1389,1392,1395,1399,1403,1407,1411,1416,1419] (by apply splitFees 1367 [1360,1361,1362,1364,1365,1367] [1368,1369,1371,1373,1375,1377] <;> decide +kernel) (by apply splitFees 1395 [1380,1383,1386,1389,1392,1395] [1399,1403,1407,1411,1416,1419] <;> decide +kernel))

private def rows24 : List Row :=
  [mark 43 1 26,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 58 1 27,mark 61 1 60,mark 62 1 29,mark 63 1 6,
   mark 64 1 32,mark 65 1 12,mark 35 2 27,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 48,mark 42 2 1,mark 43 2 17,mark 27 3 19,
   mark 28 3 10,mark 29 3 33,mark 31 3 30,mark 32 3 16,
   mark 33 3 3,mark 23 4 16,mark 24 4 4,mark 25 4 20,
   mark 26 4 11,mark 23 5 9,pin 225 5 175]
private def layer24 : List Row :=
  [mark 52 1 22,mark 53 1 60,mark 57 1 35,mark 59 1 70,
   mark 63 1 28,mark 33 2 17,mark 34 2 15,mark 35 2 2]
theorem band24 : FiniteCuts19227.Band 24 24 1360 1419 :=
  bands (h:=1400) rows24 layer24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    21 15 18 286 200 [1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1374,1376,1378,1380,1382,1384,1386,1388,1390,1392,1394,1396,1399,1402,1405,1408,1411,1414,1417,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 50 [35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by exact splitFees 1378 [1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1374,1376,1378] [1380,1382,1384,1386,1388,1390,1392,1394,1396,1399,1402,1405,1408,1411,1414,1417,1419] (by apply splitFees 1367 [1360,1361,1362,1363,1364,1365,1366,1367] [1368,1369,1370,1371,1372,1374,1376,1378] <;> decide +kernel) (by exact splitFees 1394 [1380,1382,1384,1386,1388,1390,1392,1394] [1396,1399,1402,1405,1408,1411,1414,1417,1419] (by decide +kernel) (by apply splitFees 1405 [1396,1399,1402,1405] [1408,1411,1414,1417,1419] <;> decide +kernel)))

end JSP233.Width1360Window

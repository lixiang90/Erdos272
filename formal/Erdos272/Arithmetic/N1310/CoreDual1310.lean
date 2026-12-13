module

public import Erdos272.Certificates.N1310.Dual1310Bands

@[expose] public section
namespace JSP233.Dual1310Window
open RowWindow (Row)
open Width1360Window (bands splitFees)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21 : List Row :=
  [mark 43 1 24,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 5,mark 48 1 8,mark 49 1 46,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 57 1 35,
   mark 58 1 27,mark 61 1 60,mark 62 1 29,mark 64 1 32,
   mark 65 1 54,mark 31 2 4,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 19,mark 25 3 8,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 26,
   mark 20 4 6,mark 21 4 11,mark 22 4 9,mark 23 4 25,
   mark 24 4 4,mark 25 4 12,pin 225 5 233]
private def layer21 : List Row :=
  [mark 47 1 49,mark 50 1 15,mark 55 1 42,mark 56 1 20,
   mark 59 1 70,mark 63 1 33]
theorem band21 : FiniteCuts19227.Band 21 21 1310 1359 :=
  dualBands (h:=1500) rows21 layer21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    19 13 16 17 0 521 [1310,1311,1312,1313,1314,1315,1316,1318,1320,1322,1324,1326,1328,1330,1332,1334,1336,1339,1342,1345,1348,1351,1355,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 50 [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1326 [1310,1311,1312,1313,1314,1315,1316,1318,1320,1322,1324,1326] [1328,1330,1332,1334,1336,1339,1342,1345,1348,1351,1355,1359] (by apply splitDual 1315 [1310,1311,1312,1313,1314,1315] [1316,1318,1320,1322,1324,1326] <;> decide +kernel) (by apply splitDual 1339 [1328,1330,1332,1334,1336,1339] [1342,1345,1348,1351,1355,1359] <;> decide +kernel))

private def rows22 : List Row :=
  [mark 43 1 29,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 57 1 16,mark 58 1 27,mark 62 1 29,mark 64 1 32,
   mark 65 1 59,mark 32 2 6,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 14,mark 25 3 12,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 33,mark 31 3 30,mark 32 3 7,
   mark 21 4 11,mark 22 4 9,mark 23 4 25,mark 24 4 4,
   mark 25 4 8,mark 20 5 6,pin 225 5 220]
private def layer22 : List Row :=
  [mark 49 1 46,mark 56 1 20,mark 57 1 20,mark 59 1 70,
   mark 61 1 60,mark 63 1 33,mark 66 1 5,mark 67 1 4,
   mark 32 2 4]
theorem band22 : FiniteCuts19227.Band 22 22 1310 1359 :=
  dualBands (h:=1500) rows22 layer22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    20 13 17 18 0 493 [1310,1311,1312,1313,1314,1315,1316,1317,1318,1320,1321,1323,1325,1327,1329,1331,1333,1335,1338,1341,1344,1347,1350,1353,1357,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 51 [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1325 [1310,1311,1312,1313,1314,1315,1316,1317,1318,1320,1321,1323,1325] [1327,1329,1331,1333,1335,1338,1341,1344,1347,1350,1353,1357,1359] (by exact splitDual 1315 [1310,1311,1312,1313,1314,1315] [1316,1317,1318,1320,1321,1323,1325] (by decide +kernel) (by apply splitDual 1318 [1316,1317,1318] [1320,1321,1323,1325] <;> decide +kernel)) (by exact splitDual 1338 [1327,1329,1331,1333,1335,1338] [1341,1344,1347,1350,1353,1357,1359] (by decide +kernel) (by apply splitDual 1347 [1341,1344,1347] [1350,1353,1357,1359] <;> decide +kernel)))

end JSP233.Dual1310Window

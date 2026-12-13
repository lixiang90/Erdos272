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

private def rows19 : List Row :=
  [mark 43 1 39,mark 44 1 18,mark 45 1 21,mark 49 1 46,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 69,mark 61 1 60,mark 63 1 33,mark 64 1 32,
   mark 65 1 59,mark 66 1 5,mark 67 1 27,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 48,mark 42 2 1,mark 43 2 5,
   mark 22 3 5,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 33,
   mark 18 4 3,mark 19 4 19,mark 20 4 6,mark 21 4 11,
   mark 22 4 5,pin 225 4 140,pin 225 5 157]
private def layer19 : List Row :=
  [mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 50 1 15,
   mark 59 1 2,mark 62 1 29]
theorem band19 : FiniteCuts19227.Band 19 19 1310 1359 :=
  dualBands (h:=1600) rows19 layer19 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    17 12 15 16 0 673 [1311,1313,1315,1317,1320,1323,1326,1329,1332,1335,1338,1342,1346,1350,1354,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 50 [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1329 [1311,1313,1315,1317,1320,1323,1326,1329] [1332,1335,1338,1342,1346,1350,1354,1359] (by apply splitDual 1317 [1311,1313,1315,1317] [1320,1323,1326,1329] <;> decide +kernel) (by apply splitDual 1342 [1332,1335,1338,1342] [1346,1350,1354,1359] <;> decide +kernel))

private def rows20 : List Row :=
  [mark 43 1 5,mark 44 1 18,mark 47 1 33,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 59 1 70,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 32,mark 65 1 59,mark 67 1 67,mark 68 1 30,
   mark 32 2 11,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 48,mark 42 2 1,mark 43 2 38,
   mark 24 3 2,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 33,mark 31 3 30,mark 32 3 5,
   mark 18 4 3,mark 19 4 19,mark 20 4 6,mark 21 4 11,
   mark 22 4 9,mark 23 4 25,mark 24 4 3,pin 225 5 270]
private def layer20 : List Row :=
  [mark 45 1 21,mark 46 1 21,mark 47 1 21,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 58 1 27,mark 66 1 5,mark 69 1 6]
theorem band20 : FiniteCuts19227.Band 20 20 1310 1359 :=
  dualBands (h:=1650) rows20 layer20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    18 12 15 16 0 601 [1310,1312,1314,1316,1318,1320,1322,1325,1328,1331,1334,1337,1341,1345,1350,1355,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 51 [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1325 [1310,1312,1314,1316,1318,1320,1322,1325] [1328,1331,1334,1337,1341,1345,1350,1355,1359] (by apply splitDual 1316 [1310,1312,1314,1316] [1318,1320,1322,1325] <;> decide +kernel) (by apply splitDual 1337 [1328,1331,1334,1337] [1341,1345,1350,1355,1359] <;> decide +kernel))

end JSP233.Dual1310Window

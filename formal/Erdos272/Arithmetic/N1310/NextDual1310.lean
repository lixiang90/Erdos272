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

private def rows23 : List Row :=
  [mark 45 1 21,mark 49 1 46,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 15,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 32 2 13,mark 34 2 12,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 48,mark 42 2 1,mark 43 2 7,mark 26 3 2,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 30,
   mark 32 3 4,mark 22 4 9,mark 23 4 25,mark 24 4 4,
   mark 25 4 20,mark 26 4 9,pin 225 5 172,pin 225 6 15]
private def layer23 : List Row :=
  [mark 43 1 36,mark 44 1 18,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 58 1 13,mark 33 2 19,mark 34 2 4]
theorem band23 : FiniteCuts19227.Band 23 23 1310 1359 :=
  dualBands (h:=1400) rows23 layer23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    21 13 18 19 0 422 [1311,1313,1315,1317,1320,1323,1326,1329,1332,1335,1338,1342,1345,1349,1353,1357,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 49 [34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1329 [1311,1313,1315,1317,1320,1323,1326,1329] [1332,1335,1338,1342,1345,1349,1353,1357,1359] (by apply splitDual 1317 [1311,1313,1315,1317] [1320,1323,1326,1329] <;> decide +kernel) (by apply splitDual 1342 [1332,1335,1338,1342] [1345,1349,1353,1357,1359] <;> decide +kernel))

private def rows24 : List Row :=
  [mark 45 1 21,mark 48 1 8,mark 49 1 46,mark 51 1 32,
   mark 53 1 60,mark 55 1 42,mark 57 1 35,mark 61 1 60,
   mark 62 1 2,mark 64 1 32,mark 37 2 17,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 38,mark 28 3 9,mark 29 3 33,mark 31 3 30,
   mark 32 3 12,mark 33 3 19,mark 34 3 4,mark 25 4 20,
   mark 26 4 11,mark 27 4 19,mark 28 4 2,mark 22 5 9,
   mark 23 5 25,mark 24 5 4,mark 25 5 1,pin 225 6 146]
private def layer24 : List Row :=
  [mark 43 1 6,mark 44 1 18,mark 46 1 21,mark 47 1 53,
   mark 50 1 15,mark 52 1 22,mark 54 1 9,mark 56 1 20,
   mark 58 1 27,mark 59 1 70,mark 62 1 28,mark 63 1 33,
   mark 65 1 42,mark 34 2 12,mark 35 2 28,mark 36 2 6,
   mark 37 2 20,mark 32 3 5]
theorem band24 : FiniteCuts19227.Band 24 24 1310 1359 :=
  dualBands (h:=1400) rows24 layer24 [14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    22 13 18 19 0 338 [1311,1313,1315,1318,1320,1323,1326,1329,1332,1335,1338,1342,1346,1350,1354,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 51 [36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1329 [1311,1313,1315,1318,1320,1323,1326,1329] [1332,1335,1338,1342,1346,1350,1354,1359] (by apply splitDual 1318 [1311,1313,1315,1318] [1320,1323,1326,1329] <;> decide +kernel) (by apply splitDual 1342 [1332,1335,1338,1342] [1346,1350,1354,1359] <;> decide +kernel))

end JSP233.Dual1310Window

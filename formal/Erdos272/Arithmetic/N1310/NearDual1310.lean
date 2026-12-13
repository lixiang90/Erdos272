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

private def rows25 : List Row :=
  [mark 44 1 18,mark 47 1 53,mark 53 1 60,mark 57 1 24,
   mark 59 1 70,mark 61 1 60,mark 41 2 48,mark 42 2 1,
   mark 43 2 25,mark 29 3 31,mark 31 3 30,mark 32 3 16,
   mark 33 3 8,mark 25 4 19,mark 26 4 11,mark 27 4 19,
   mark 28 4 10,mark 29 4 3,mark 23 5 21,mark 24 5 4,
   mark 25 5 1,mark 23 6 4,pin 225 6 125]
private def layer25 : List Row :=
  [mark 43 1 10,mark 45 1 21,mark 46 1 21,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 12,
   mark 58 1 27,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 12,mark 34 2 9,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 43 2 9,mark 33 3 12,mark 34 3 6]
theorem band25 : FiniteCuts19227.Band 25 25 1310 1359 :=
  dualBands (h:=1350) rows25 layer25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    23 13 18 19 0 284 [1315,1320,1326,1332,1339,1346,1353,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 51 [36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitDual 1332 [1315,1320,1326,1332] [1339,1346,1353,1359] <;> decide +kernel)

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
theorem band26 : FiniteCuts19227.Band 26 26 1310 1359 :=
  bands (h:=1300) rows26 [] [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    26 15 19 612 127 [1313,1317,1321,1325,1330,1335,1340,1345,1350,1356,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 40 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39] [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel) (by decide +kernel)
    (by apply splitFees 1330 [1313,1317,1321,1325,1330] [1335,1340,1345,1350,1356,1359] <;> decide +kernel)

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
theorem band27 : FiniteCuts19227.Band 27 27 1310 1359 :=
  bands (h:=1350) rows27 [] [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    27 16 20 657 121 [1316,1323,1331,1339,1348,1357,1359]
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
theorem band28 : FiniteCuts19227.Band 28 29 1310 1359 :=
  bands (h:=1300) rows28 [] [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    28 16 21 700 91 [1319,1329,1340,1351,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 41 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40] [41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.Dual1310Window

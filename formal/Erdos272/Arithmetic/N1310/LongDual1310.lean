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

private def rows30 : List Row :=
  [mark 45 1 13,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 28,mark 37 2 8,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 43,mark 44 2 18,mark 45 2 8,mark 33 3 12,
   mark 34 3 15,mark 35 3 28,mark 36 3 6,mark 37 3 28,
   mark 31 4 17,mark 32 4 16,mark 33 4 7,mark 29 5 23,
   mark 31 5 13,mark 29 6 1,mark 29 7 10,pin 225 6 24]
theorem band30 : FiniteCuts19227.Band 30 32 1310 1359 :=
  bands (h:=1200) rows30 [] [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    30 9 15 854 29 [1340,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 40 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39] [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows33 : List Row :=
  [mark 48 1 4,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 59,mark 66 1 5,mark 67 1 21,mark 40 2 7,
   mark 41 2 48,mark 42 2 1,mark 43 2 43,mark 44 2 18,
   mark 45 2 21,mark 46 2 21,mark 47 2 53,mark 48 2 5,
   mark 37 3 28,mark 38 3 17,mark 39 3 26,mark 40 3 6,
   mark 34 4 13,mark 35 4 28,mark 36 4 6,mark 37 4 9,
   mark 32 5 3,mark 33 5 19,mark 34 5 3,mark 32 6 14,
   pin 225 5 3]
theorem band33 : FiniteCuts19227.Band 33 37 1310 1359 :=
  bands (h:=1300) rows33 [] [19,21,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    33 3 13 1211 3 [1353,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 45 [19,21,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows38 : List Row :=
  [mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 67,mark 68 1 6,mark 41 2 32,
   mark 42 2 1,mark 43 2 43,mark 44 2 18,mark 45 2 21,
   mark 46 2 21,mark 47 2 53,mark 48 2 8,mark 37 3 27,
   mark 38 3 17,mark 39 3 26,mark 40 3 12,mark 41 3 16,
   mark 37 4 10]
theorem band38 : FiniteCuts19227.Band 38 44 1310 1359 :=
  bands (h:=1350) rows38 [] [26,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68]
    38 38 38 1349 0 [1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 49 [26,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows45 : List Row :=
  [mark 49 1 34,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 23,mark 44 2 18,mark 45 2 21,
   mark 46 2 21,mark 47 2 53,mark 48 2 8,mark 49 2 12]
theorem band45 : FiniteCuts19227.Band 45 100 1310 1359 :=
  bands (h:=1300) rows45 [] [34,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    45 45 45 1300 0 [1310,1311,1312,1314,1316,1318,1320,1323,1326,1330,1334,1339,1344,1350,1357,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by apply splitFees 1323 [1310,1311,1312,1314,1316,1318,1320,1323] [1326,1330,1334,1339,1344,1350,1357,1359] <;> decide +kernel)

private def rows101 : List Row :=
  []
theorem band101 : FiniteCuts19227.Band 101 109 1310 1319 :=
  bands (h:=1150) rows101 [] [95]
    101 1 1 1150 0 [1311,1313,1315,1318,1319]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows110 : List Row :=
  []
theorem band110 : FiniteCuts19227.Band 101 110 1320 1331 :=
  bands (h:=1150) rows110 [] [95]
    101 1 1 1150 0 [1321,1323,1326,1329,1331]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows111 : List Row :=
  []
theorem band111 : FiniteCuts19227.Band 101 111 1332 1343 :=
  bands (h:=1150) rows111 [] [95]
    101 1 1 1150 0 [1333,1336,1339,1342,1343]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows112 : List Row :=
  []
theorem band112 : FiniteCuts19227.Band 101 112 1344 1355 :=
  bands (h:=1150) rows112 [] [95]
    101 1 1 1150 0 [1345,1348,1351,1355]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows113 : List Row :=
  []
theorem band113 : FiniteCuts19227.Band 101 113 1356 1359 :=
  bands (h:=1150) rows113 [] [95]
    101 1 1 1150 0 [1358,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.Dual1310Window

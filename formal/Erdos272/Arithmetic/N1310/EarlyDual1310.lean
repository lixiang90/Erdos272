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

private def rows17 : List Row :=
  [mark 35 1 10,mark 36 1 6,mark 40 1 12,mark 41 1 48,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 49 1 46,mark 50 1 15,mark 54 1 9,mark 55 1 42,
   mark 57 1 25,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 17 2 18,
   mark 18 2 3,mark 19 2 19,mark 20 2 6,mark 21 2 11,
   mark 22 2 9,mark 23 2 25,mark 24 2 4,mark 25 2 20,
   mark 26 2 11,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 19,mark 16 3 8,pin 225 3 504,pin 225 4 17]
private def layer17 : List Row :=
  [mark 37 1 36,mark 38 1 17,mark 39 1 26,mark 42 1 1,
   mark 43 1 43,mark 48 1 8,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 56 1 20,mark 57 1 10,mark 65 1 17]
theorem band17 : FiniteCuts19227.Band 17 17 1310 1359 :=
  bands (h:=1750) rows17 layer17 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    15 12 13 21 561 [1312,1316,1320,1325,1330,1336,1342,1349,1356,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 49 [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by apply splitFees 1330 [1312,1316,1320,1325,1330] [1336,1342,1349,1356,1359] <;> decide +kernel)

private def rows18 : List Row :=
  [mark 41 1 3,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 61 1 60,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 2,mark 67 1 67,mark 68 1 30,mark 69 1 31,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 45,mark 17 3 18,mark 18 3 3,mark 19 3 19,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   pin 225 4 390,pin 225 5 5]
private def layer18 : List Row :=
  [mark 42 1 1,mark 43 1 43,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 65 1 57,
   mark 66 1 5]
theorem band18 : FiniteCuts19227.Band 18 18 1310 1359 :=
  bands (h:=1800) rows18 layer18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    16 12 14 156 444 [1313,1317,1321,1326,1331,1337,1344,1351,1359]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 50 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by apply splitFees 1326 [1313,1317,1321,1326] [1331,1337,1344,1351,1359] <;> decide +kernel)

end JSP233.Dual1310Window

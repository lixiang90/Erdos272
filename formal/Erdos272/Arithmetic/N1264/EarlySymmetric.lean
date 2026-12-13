module

public import Erdos272.Certificates.N1264.SymmetricBands

@[expose] public section
namespace JSP233.SymmetricWindow
open RowWindow (Row)
open Width1360Window (bands splitFees)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17 : List Row :=
  [mark 38 1 17,mark 41 1 48,mark 43 1 43,mark 44 1 18,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 53 1 60,mark 54 1 9,
   mark 56 1 6,mark 57 1 35,mark 59 1 70,mark 62 1 29,
   mark 63 1 33,mark 65 1 10,mark 20 2 6,mark 21 2 11,
   mark 22 2 9,mark 23 2 25,mark 24 2 4,mark 25 2 20,
   mark 26 2 11,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 13,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,pin 225 3 320,
   pin 225 4 137]
private def layer17 : List Row :=
  [mark 37 1 23,mark 39 1 26,mark 40 1 12,mark 42 1 1,
   mark 45 1 21,mark 52 1 22,mark 55 1 42,mark 56 1 14,
   mark 58 1 27,mark 61 1 60,mark 64 1 32]
theorem band17 : FiniteCuts19227.Band 17 17 1264 1309 :=
  bands (h:=1680) rows17 layer17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    15 12 13 60 500 [1264,1266,1268,1270,1272,1274,1276,1279,1282,1285,1288,1292,1296,1300,1305,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 48 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by apply splitFees 1279 [1264,1266,1268,1270,1272,1274,1276,1279] [1282,1285,1288,1292,1296,1300,1305,1309] <;> decide +kernel)

private def rows18 : List Row :=
  [mark 41 1 28,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 67,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 66 1 5,
   mark 67 1 53,mark 27 2 9,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 20,mark 17 3 18,
   mark 18 3 3,mark 19 3 19,mark 20 3 6,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 11,pin 225 4 365,pin 225 5 5]
private def layer18 : List Row :=
  [mark 59 1 4,mark 65 1 59]
theorem band18 : FiniteCuts19227.Band 18 18 1264 1309 :=
  dualBands (h:=1700) rows18 layer18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    17 12 14 15 0 787 [1270,1277,1285,1294,1303,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 50 [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

end JSP233.SymmetricWindow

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

private def rows19 : List Row :=
  [mark 41 1 46,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 13,mark 61 1 60,
   mark 63 1 33,mark 64 1 32,mark 65 1 14,mark 27 2 1,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 2,mark 19 3 18,mark 20 3 6,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 18 4 3,mark 19 4 2,
   pin 225 4 323]
private def layer19 : List Row :=
  [mark 59 1 58,mark 62 1 29]
theorem band19 : FiniteCuts19227.Band 19 19 1264 1309 :=
  dualBands (h:=1550) rows19 layer19 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    18 12 15 16 0 688 [1266,1270,1274,1278,1283,1288,1293,1299,1305,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 49 [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitDual 1283 [1266,1270,1274,1278,1283] [1288,1293,1299,1305,1309] <;> decide +kernel)

private def rows20 : List Row :=
  [mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 49 1 46,
   mark 50 1 15,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 19,mark 31 2 12,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 45,
   mark 23 3 2,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 18,
   mark 19 4 19,mark 20 4 6,mark 21 4 11,mark 22 4 9,
   mark 23 4 23,pin 225 5 240]
private def layer20 : List Row :=
  [mark 41 1 3,mark 42 1 1,mark 43 1 43,mark 47 1 53,
   mark 48 1 8,mark 51 1 32,mark 61 1 60,mark 65 1 29]
theorem band20 : FiniteCuts19227.Band 20 20 1264 1309 :=
  dualBands (h:=1500) rows20 layer20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    19 12 15 16 0 521 [1264,1265,1266,1268,1270,1272,1274,1276,1278,1280,1282,1284,1287,1290,1293,1296,1299,1302,1305,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 49 [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1280 [1264,1265,1266,1268,1270,1272,1274,1276,1278,1280] [1282,1284,1287,1290,1293,1296,1299,1302,1305,1309] (by apply splitDual 1270 [1264,1265,1266,1268,1270] [1272,1274,1276,1278,1280] <;> decide +kernel) (by apply splitDual 1293 [1282,1284,1287,1290,1293] [1296,1299,1302,1305,1309] <;> decide +kernel))

end JSP233.SymmetricWindow

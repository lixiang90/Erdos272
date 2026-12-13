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

private def rows21 : List Row :=
  [mark 43 1 42,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 57 1 35,mark 58 1 27,mark 61 1 24,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 6,
   mark 31 2 12,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 1,mark 25 3 11,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 33,mark 31 3 18,mark 20 4 6,
   mark 21 4 11,mark 22 4 9,mark 23 4 25,mark 24 4 4,
   mark 25 4 9,pin 225 5 221]
private def layer21 : List Row :=
  [mark 47 1 53,mark 48 1 8,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 59 1 70,mark 61 1 37]
theorem band21 : FiniteCuts19227.Band 21 21 1264 1309 :=
  dualBands (h:=1440) rows21 layer21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    20 12 16 17 0 481 [1264,1265,1266,1267,1268,1269,1270,1272,1274,1276,1278,1280,1282,1284,1286,1288,1290,1292,1295,1298,1301,1304,1308,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 50 [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1280 [1264,1265,1266,1267,1268,1269,1270,1272,1274,1276,1278,1280] [1282,1284,1286,1288,1290,1292,1295,1298,1301,1304,1308,1309] (by apply splitDual 1269 [1264,1265,1266,1267,1268,1269] [1270,1272,1274,1276,1278,1280] <;> decide +kernel) (by apply splitDual 1292 [1282,1284,1286,1288,1290,1292] [1295,1298,1301,1304,1308,1309] <;> decide +kernel))

private def rows22 : List Row :=
  [mark 41 1 17,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 46 1 21,mark 48 1 8,mark 49 1 46,mark 51 1 32,
   mark 53 1 22,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 61 1 60,mark 62 1 29,mark 35 2 17,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 32,mark 25 3 13,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 26,
   mark 21 4 5,mark 22 4 9,mark 23 4 25,mark 24 4 4,
   mark 25 4 8,mark 21 5 6,pin 225 5 195]
private def layer22 : List Row :=
  [mark 45 1 21,mark 47 1 53,mark 50 1 15,mark 52 1 22,
   mark 53 1 39,mark 54 1 9,mark 59 1 70,mark 63 1 33,
   mark 64 1 1,mark 31 2 4,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 12]
theorem band22 : FiniteCuts19227.Band 22 22 1264 1309 :=
  dualBands (h:=1377) rows22 layer22 [13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    21 13 17 18 0 426 [1264,1265,1266,1267,1268,1269,1271,1273,1275,1277,1279,1281,1283,1285,1287,1290,1292,1295,1298,1301,1304,1308,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 50 [35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1279 [1264,1265,1266,1267,1268,1269,1271,1273,1275,1277,1279] [1281,1283,1285,1287,1290,1292,1295,1298,1301,1304,1308,1309] (by apply splitDual 1268 [1264,1265,1266,1267,1268] [1269,1271,1273,1275,1277,1279] <;> decide +kernel) (by apply splitDual 1292 [1281,1283,1285,1287,1290,1292] [1295,1298,1301,1304,1308,1309] <;> decide +kernel))

end JSP233.SymmetricWindow

module

public import Erdos272.Certificates.N1200.DescentBands

@[expose] public section
namespace JSP233.DescentWindow
open RowWindow (Row)
open Width1360Window (bands splitFees)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23 : List Row :=
  [mark 46 1 21,mark 48 1 8,mark 49 1 46,mark 51 1 32,
   mark 52 1 22,mark 56 1 20,mark 57 1 35,mark 59 1 40,
   mark 61 1 60,mark 62 1 29,mark 63 1 6,mark 27 3 9,
   mark 28 3 10,mark 29 3 33,mark 31 3 30,mark 32 3 8,
   mark 24 4 22,mark 25 4 20,mark 26 4 11,mark 27 4 10,
   mark 22 5 9,mark 23 5 8,pin 225 5 56,pin 225 6 96]
private def layer23 : List Row :=
  [mark 41 1 5,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 47 1 53,mark 50 1 15,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 58 1 27,mark 59 1 30,
   mark 32 2 9,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 44]
theorem band23 : FiniteCuts19227.Band 23 23 1200 1263 :=
  dualBands (h:=1305) rows23 layer23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    22 12 16 18 0 329 [1200,1202,1204,1206,1208,1210,1213,1216,1219,1222,1225,1228,1232,1236,1240,1244,1248,1253,1258,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] (by decide +kernel) (by apply splitCells 49 [34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1222 [1200,1202,1204,1206,1208,1210,1213,1216,1219,1222] [1225,1228,1232,1236,1240,1244,1248,1253,1258,1263] (by apply splitDual 1208 [1200,1202,1204,1206,1208] [1210,1213,1216,1219,1222] <;> decide +kernel) (by apply splitDual 1240 [1225,1228,1232,1236,1240] [1244,1248,1253,1258,1263] <;> decide +kernel))

private def rows24 : List Row :=
  [mark 43 1 4,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 48 1 8,mark 51 1 32,mark 52 1 22,mark 54 1 9,
   mark 58 1 27,mark 59 1 56,mark 64 1 32,mark 65 1 25,
   mark 38 2 13,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 40,mark 28 3 2,mark 29 3 33,
   mark 31 3 20,mark 32 3 16,mark 33 3 19,mark 34 3 10,
   mark 26 4 22,mark 27 4 19,mark 28 4 9,mark 23 5 25,
   mark 24 5 4,mark 25 5 9,pin 225 6 143]
private def layer24 : List Row :=
  [mark 46 1 21,mark 49 1 46,mark 50 1 15,mark 53 1 60,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 59 1 14,
   mark 61 1 60,mark 62 1 29,mark 63 1 33,mark 34 2 6,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 4,
   mark 31 3 10]
theorem band24 : FiniteCuts19227.Band 24 24 1200 1263 :=
  dualBands (h:=1380) rows24 layer24 [14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    22 12 17 19 0 316 [1201,1204,1207,1210,1213,1217,1221,1225,1230,1235,1240,1246,1252,1259,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 51 [36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1221 [1201,1204,1207,1210,1213,1217,1221] [1225,1230,1235,1240,1246,1252,1259,1263] (by apply splitDual 1207 [1201,1204,1207] [1210,1213,1217,1221] <;> decide +kernel) (by apply splitDual 1240 [1225,1230,1235,1240] [1246,1252,1259,1263] <;> decide +kernel))

end JSP233.DescentWindow

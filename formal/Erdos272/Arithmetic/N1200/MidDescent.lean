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

private def rows19 : List Row :=
  [mark 41 1 46,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 2,mark 61 1 60,
   mark 63 1 33,mark 64 1 32,mark 65 1 14,mark 27 2 1,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 2,mark 20 3 24,mark 21 3 11,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 18 4 3,mark 19 4 2,pin 225 4 323]
private def layer19 : List Row :=
  [mark 59 1 69,mark 62 1 29]
theorem band19 : FiniteCuts19227.Band 19 19 1200 1263 :=
  dualBands (h:=1550) rows19 layer19 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    18 12 15 16 0 677 [1200,1201,1203,1205,1207,1210,1213,1216,1219,1223,1227,1231,1236,1241,1247,1253,1260,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 49 [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1219 [1200,1201,1203,1205,1207,1210,1213,1216,1219] [1223,1227,1231,1236,1241,1247,1253,1260,1263] (by apply splitDual 1205 [1200,1201,1203,1205] [1207,1210,1213,1216,1219] <;> decide +kernel) (by apply splitDual 1236 [1223,1227,1231,1236] [1241,1247,1253,1260,1263] <;> decide +kernel))

private def rows20 : List Row :=
  [mark 42 1 1,mark 49 1 46,mark 51 1 32,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 25,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,mark 64 1 31,mark 31 2 20,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 27,mark 23 3 5,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 33,
   mark 31 3 10,mark 19 4 19,mark 20 4 6,mark 21 4 11,
   mark 22 4 9,mark 23 4 20,pin 225 5 228]
private def layer20 : List Row :=
  [mark 41 1 21,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 50 1 15,
   mark 52 1 22,mark 57 1 11]
theorem band20 : FiniteCuts19227.Band 20 20 1200 1263 :=
  dualBands (h:=1440) rows20 layer20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    19 12 15 16 0 487 [1200,1201,1203,1205,1207,1209,1211,1214,1217,1220,1223,1226,1230,1233,1237,1241,1245,1249,1254,1259,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 49 [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1220 [1200,1201,1203,1205,1207,1209,1211,1214,1217,1220] [1223,1226,1230,1233,1237,1241,1245,1249,1254,1259,1263] (by apply splitDual 1207 [1200,1201,1203,1205,1207] [1209,1211,1214,1217,1220] <;> decide +kernel) (by apply splitDual 1237 [1223,1226,1230,1233,1237] [1241,1245,1249,1254,1259,1263] <;> decide +kernel))

end JSP233.DescentWindow

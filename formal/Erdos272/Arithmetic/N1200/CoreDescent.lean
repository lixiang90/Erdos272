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

private def rows21 : List Row :=
  [mark 43 1 43,mark 45 1 21,mark 46 1 21,mark 48 1 8,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 56 1 20,mark 57 1 35,mark 59 1 70,
   mark 61 1 58,mark 63 1 7,mark 32 2 12,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 26,
   mark 25 3 15,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 33,mark 31 3 8,mark 21 4 17,mark 22 4 9,
   mark 23 4 25,mark 24 4 4,mark 25 4 5,pin 225 5 205]
private def layer21 : List Row :=
  [mark 41 1 22,mark 42 1 1,mark 44 1 18,mark 47 1 53,
   mark 49 1 46,mark 55 1 42,mark 58 1 27,mark 61 1 3,
   mark 62 1 29,mark 31 2 23,mark 32 2 5]
theorem band21 : FiniteCuts19227.Band 21 21 1200 1263 :=
  dualBands (h:=1360) rows21 layer21 [13,14,15,16,17,18,19,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    20 12 16 17 0 439 [1200,1201,1202,1204,1206,1208,1210,1212,1214,1216,1218,1220,1223,1225,1228,1231,1234,1237,1240,1244,1248,1252,1256,1260,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [13,14,15,16,17,18,19,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] (by decide +kernel) (by apply splitCells 49 [35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1220 [1200,1201,1202,1204,1206,1208,1210,1212,1214,1216,1218,1220] [1223,1225,1228,1231,1234,1237,1240,1244,1248,1252,1256,1260,1263] (by apply splitDual 1208 [1200,1201,1202,1204,1206,1208] [1210,1212,1214,1216,1218,1220] <;> decide +kernel) (by exact splitDual 1237 [1223,1225,1228,1231,1234,1237] [1240,1244,1248,1252,1256,1260,1263] (by decide +kernel) (by apply splitDual 1248 [1240,1244,1248] [1252,1256,1260,1263] <;> decide +kernel)))

private def rows22 : List Row :=
  [mark 41 1 24,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 54 1 9,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 30,
   mark 61 1 60,mark 62 1 29,mark 35 2 2,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 24,mark 25 3 14,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 33,mark 31 3 23,mark 23 4 40,
   mark 24 4 4,mark 25 4 6,mark 21 5 6,pin 225 5 190]
private def layer22 : List Row :=
  [mark 45 1 21,mark 46 1 21,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 55 1 42,mark 59 1 41,
   mark 63 1 14,mark 31 2 7,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 27]
theorem band22 : FiniteCuts19227.Band 22 22 1200 1263 :=
  dualBands (h:=1352) rows22 layer22 [13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    21 13 17 18 0 408 [1200,1201,1203,1205,1207,1209,1211,1213,1216,1219,1222,1225,1228,1231,1235,1239,1243,1248,1253,1258,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] (by decide +kernel) (by apply splitCells 49 [35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1219 [1200,1201,1203,1205,1207,1209,1211,1213,1216,1219] [1222,1225,1228,1231,1235,1239,1243,1248,1253,1258,1263] (by apply splitDual 1207 [1200,1201,1203,1205,1207] [1209,1211,1213,1216,1219] <;> decide +kernel) (by apply splitDual 1235 [1222,1225,1228,1231,1235] [1239,1243,1248,1253,1258,1263] <;> decide +kernel))

end JSP233.DescentWindow

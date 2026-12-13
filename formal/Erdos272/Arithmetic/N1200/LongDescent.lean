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
theorem band30 : FiniteCuts19227.Band 30 32 1200 1263 :=
  bands (h:=1200) rows30 [] [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    30 8 15 854 29 [1224,1251,1263]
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
theorem band33 : FiniteCuts19227.Band 33 37 1200 1263 :=
  bands (h:=1300) rows33 [] [19,21,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    33 3 13 1211 3 [1233,1263]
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
theorem band38 : FiniteCuts19227.Band 38 44 1200 1263 :=
  bands (h:=1350) rows38 [] [26,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68]
    38 38 38 1349 0 [1240,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 49 [26,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows45 : List Row :=
  [mark 46 1 2,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 2,mark 44 2 18,mark 45 2 21,mark 46 2 19]
theorem band45 : FiniteCuts19227.Band 45 90 1200 1263 :=
  bands (h:=1150) rows45 [] [35,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    45 45 45 1150 0 [1204,1210,1216,1223,1231,1240,1250,1260,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by apply splitFees 1223 [1204,1210,1216,1223] [1231,1240,1250,1260,1263] <;> decide +kernel)

private def rows91 : List Row :=
  []
theorem band91 : FiniteCuts19227.Band 91 100 1200 1263 :=
  bands (h:=1040) rows91 [] [85]
    91 91 91 1040 0 [1200,1201,1203,1205,1207,1210,1213,1216,1220,1224,1228,1233,1239,1245,1252,1260,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by exact splitFees 1216 [1200,1201,1203,1205,1207,1210,1213,1216] [1220,1224,1228,1233,1239,1245,1252,1260,1263] (by decide +kernel) (by apply splitFees 1233 [1220,1224,1228,1233] [1239,1245,1252,1260,1263] <;> decide +kernel))

private def rows101 : List Row :=
  []
theorem band101 : FiniteCuts19227.Band 101 101 1212 1223 :=
  bands (h:=1040) rows101 [] [95]
    101 1 1 1040 0 [1213,1215,1218,1221,1223]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows102 : List Row :=
  []
theorem band102 : FiniteCuts19227.Band 101 102 1224 1235 :=
  bands (h:=1040) rows102 [] [95]
    101 1 1 1040 0 [1225,1227,1230,1233,1235]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows103 : List Row :=
  []
theorem band103 : FiniteCuts19227.Band 101 103 1236 1247 :=
  bands (h:=1040) rows103 [] [95]
    101 1 1 1040 0 [1237,1240,1243,1246,1247]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows104 : List Row :=
  []
theorem band104 : FiniteCuts19227.Band 101 104 1248 1259 :=
  bands (h:=1040) rows104 [] [95]
    101 1 1 1040 0 [1249,1252,1255,1258,1259]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows105 : List Row :=
  []
theorem band105 : FiniteCuts19227.Band 101 105 1260 1263 :=
  bands (h:=1040) rows105 [] [95]
    101 1 1 1040 0 [1261,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.DescentWindow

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

private def rows25 : List Row :=
  [mark 44 1 18,mark 47 1 53,mark 53 1 60,mark 57 1 35,
   mark 59 1 70,mark 61 1 40,mark 41 2 48,mark 42 2 1,
   mark 43 2 3,mark 29 3 30,mark 31 3 30,mark 32 3 16,
   mark 33 3 5,mark 25 4 19,mark 26 4 11,mark 27 4 19,
   mark 28 4 10,mark 29 4 3,mark 23 5 21,mark 24 5 4,
   mark 25 5 1,mark 23 6 4,pin 225 6 125]
private def layer25 : List Row :=
  [mark 43 1 10,mark 45 1 21,mark 46 1 21,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 58 1 27,
   mark 61 1 21,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 12,mark 34 2 9,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 43 2 31,mark 33 3 15,mark 34 3 6]
theorem band25 : FiniteCuts19227.Band 25 25 1264 1309 :=
  dualBands (h:=1350) rows25 layer25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    23 12 17 19 1 275 [1269,1275,1281,1288,1296,1304,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 51 [36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitDual 1281 [1269,1275,1281] [1288,1296,1304,1309] <;> decide +kernel)

private def rows26 : List Row :=
  [mark 54 1 9,mark 55 1 42,mark 56 1 9,mark 57 1 35,
   mark 58 1 27,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 14,mark 35 2 17,mark 43 2 12,mark 26 4 1,
   mark 27 4 19,mark 28 4 10,mark 29 4 24,mark 24 5 4,
   mark 25 5 20,mark 26 5 10,pin 225 6 105]
private def layer26 : List Row :=
  [mark 43 1 15,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 56 1 12,
   mark 59 1 70,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 17,mark 29 3 9,mark 31 3 30,mark 32 3 16,
   mark 33 3 19,mark 34 3 15,mark 35 3 11,mark 29 4 1]
theorem band26 : FiniteCuts19227.Band 26 26 1264 1309 :=
  dualBands (h:=1300) rows26 layer26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    24 12 17 19 31 227 [1273,1283,1294,1305,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 50 [36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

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
theorem band27 : FiniteCuts19227.Band 27 27 1264 1309 :=
  bands (h:=1350) rows27 [] [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    27 16 20 655 122 [1266,1269,1272,1275,1279,1283,1288,1293,1298,1304,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 41 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40] [41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel) (by decide +kernel)
    (by apply splitFees 1279 [1266,1269,1272,1275,1279] [1283,1288,1293,1298,1304,1309] <;> decide +kernel)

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
theorem band28 : FiniteCuts19227.Band 28 29 1264 1309 :=
  bands (h:=1300) rows28 [] [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    28 16 21 697 92 [1270,1277,1285,1293,1302,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 41 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40] [41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.SymmetricWindow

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
theorem band30 : FiniteCuts19227.Band 30 32 1264 1309 :=
  bands (h:=1200) rows30 [] [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    30 9 15 854 29 [1292,1309]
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
theorem band33 : FiniteCuts19227.Band 33 37 1264 1309 :=
  bands (h:=1300) rows33 [] [19,21,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    33 3 13 1211 3 [1303,1309]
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
theorem band38 : FiniteCuts19227.Band 38 44 1264 1309 :=
  bands (h:=1350) rows38 [] [26,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68]
    38 38 38 1349 0 [1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 49 [26,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows45 : List Row :=
  [mark 46 1 2,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 2,mark 44 2 18,mark 45 2 21,mark 46 2 19]
theorem band45 : FiniteCuts19227.Band 45 90 1264 1309 :=
  bands (h:=1150) rows45 [] [35,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    45 45 45 1150 0 [1275,1288,1302,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows91 : List Row :=
  []
theorem band91 : FiniteCuts19227.Band 91 100 1264 1309 :=
  bands (h:=1100) rows91 [] [85]
    91 91 91 1100 0 [1271,1280,1290,1301,1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows101 : List Row :=
  []
theorem band101 : FiniteCuts19227.Band 101 105 1264 1271 :=
  bands (h:=1060) rows101 [] [95]
    101 1 1 1060 0 [1266,1269,1271]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows106 : List Row :=
  []
theorem band106 : FiniteCuts19227.Band 101 106 1272 1283 :=
  bands (h:=1060) rows106 [] [95]
    101 1 1 1060 0 [1274,1277,1280,1283]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows107 : List Row :=
  []
theorem band107 : FiniteCuts19227.Band 101 107 1284 1295 :=
  bands (h:=1060) rows107 [] [95]
    101 1 1 1060 0 [1286,1289,1292,1295]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows108 : List Row :=
  []
theorem band108 : FiniteCuts19227.Band 101 108 1296 1307 :=
  bands (h:=1060) rows108 [] [95]
    101 1 1 1060 0 [1297,1300,1303,1306,1307]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows109 : List Row :=
  []
theorem band109 : FiniteCuts19227.Band 101 109 1308 1309 :=
  bands (h:=1060) rows109 [] [95]
    101 1 1 1060 0 [1309]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.SymmetricWindow

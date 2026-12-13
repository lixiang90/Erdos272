module

public import Erdos272.Certificates.N1360.Width1360Bands

@[expose] public section
namespace JSP233.Width1360Window
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17 : List Row :=
  [mark 38 1 17,mark 39 1 26,mark 41 1 31,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 54 1 9,mark 55 1 42,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 62 1 29,mark 63 1 33,
   mark 16 2 6,mark 17 2 18,mark 18 2 3,mark 19 2 19,
   mark 20 2 6,mark 21 2 11,mark 22 2 9,mark 23 2 25,
   mark 24 2 4,mark 25 2 20,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 13,mark 16 3 3,
   pin 225 3 526]
private def layer17 : List Row :=
  [mark 35 1 15,mark 36 1 6,mark 37 1 36,mark 40 1 12,
   mark 41 1 18,mark 52 1 22,mark 53 1 60,mark 56 1 20,
   mark 61 1 60,mark 64 1 32,mark 65 1 11]
theorem band17 : FiniteCuts19227.Band 17 17 1360 1419 :=
  bands (h:=1750) rows17 layer17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    15 12 13 19 563 [1367,1376,1386,1396,1407,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 48 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide +kernel)

private def rows18 : List Row :=
  [mark 41 1 3,mark 42 1 1,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 32,mark 66 1 1,mark 67 1 67,mark 68 1 30,
   mark 69 1 31,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 45,mark 17 3 18,mark 18 3 3,
   mark 19 3 19,mark 20 3 6,mark 21 3 11,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,pin 225 4 390,pin 225 5 5]
private def layer18 : List Row :=
  [mark 43 1 43,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 65 1 59,mark 66 1 4]
theorem band18 : FiniteCuts19227.Band 18 18 1360 1419 :=
  bands (h:=1800) rows18 layer18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    16 12 14 159 441 [1367,1376,1386,1396,1407,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 50 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide +kernel)

private def rows19 : List Row :=
  [mark 41 1 13,mark 42 1 1,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 12,mark 54 1 9,
   mark 56 1 20,mark 58 1 27,mark 59 1 70,mark 62 1 29,
   mark 63 1 33,mark 65 1 59,mark 67 1 58,mark 28 2 3,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 35,
   mark 18 3 3,mark 19 3 19,mark 20 3 6,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 8,pin 225 4 365]
private def layer19 : List Row :=
  [mark 43 1 43,mark 44 1 18,mark 53 1 49,mark 55 1 42,
   mark 57 1 35,mark 61 1 60,mark 64 1 32,mark 66 1 5]
theorem band19 : FiniteCuts19227.Band 19 19 1360 1419 :=
  bands (h:=1700) rows19 layer19 [11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    17 13 15 157 409 [1362,1365,1369,1373,1377,1382,1387,1392,1398,1404,1410,1417,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 50 [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by apply splitFees 1382 [1362,1365,1369,1373,1377,1382] [1387,1392,1398,1404,1410,1417,1419] <;> decide +kernel)

end JSP233.Width1360Window

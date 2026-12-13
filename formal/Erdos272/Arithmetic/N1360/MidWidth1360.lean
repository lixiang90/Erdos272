module

public import Erdos272.Certificates.N1360.Width1360Bands

@[expose] public section
namespace JSP233.Width1360Window
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20 : List Row :=
  [mark 44 1 5,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 52 1 22,
   mark 53 1 40,mark 55 1 42,mark 56 1 20,mark 59 1 70,
   mark 63 1 33,mark 64 1 32,mark 65 1 59,mark 66 1 5,
   mark 67 1 67,mark 68 1 30,mark 69 1 46,mark 32 2 2,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 48,mark 42 2 1,mark 43 2 43,mark 44 2 13,
   mark 25 3 16,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 33,mark 31 3 30,mark 32 3 15,mark 19 4 19,
   mark 20 4 6,mark 21 4 11,mark 22 4 9,mark 23 4 25,
   mark 24 4 4,mark 25 4 4,pin 225 5 280]
private def layer20 : List Row :=
  [mark 51 1 32,mark 53 1 21,mark 54 1 9,mark 57 1 35,
   mark 58 1 27,mark 61 1 60,mark 62 1 29]
theorem band20 : FiniteCuts19227.Band 20 20 1360 1419 :=
  bands (h:=1700) rows20 layer20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    18 13 15 321 318 [1362,1365,1368,1371,1375,1379,1383,1387,1392,1397,1403,1408,1414,1419]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 51 [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by apply splitFees 1383 [1362,1365,1368,1371,1375,1379,1383] [1387,1392,1397,1403,1408,1414,1419] <;> decide +kernel)

end JSP233.Width1360Window

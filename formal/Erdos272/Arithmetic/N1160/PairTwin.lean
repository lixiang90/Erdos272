module

public import Erdos272.Certificates.N1160.TwinBands

@[expose] public section
namespace JSP233.TwinWindow
open RowWindow (Row)
open Width1360Window (bands splitFees)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22 : List Row :=
  [mark 44 1 18,mark 49 1 46,mark 50 1 15,mark 51 1 31,
   mark 53 1 60,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 60,mark 62 1 2,mark 35 2 4,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 9,mark 25 3 17,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 16,
   mark 23 4 39,mark 24 4 4,mark 25 4 4,mark 21 5 6,
   pin 225 5 180]
private def layer22 : List Row :=
  [mark 41 1 39,mark 42 1 1,mark 43 1 43,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 51 1 2,
   mark 52 1 22,mark 54 1 9,mark 55 1 42,mark 31 2 14,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 25]
theorem band22 : FiniteCuts19227.Band 22 22 1160 1199 :=
  dualBands (h:=1300) rows22 layer22 [13,14,15,16,17,18,19,20,21,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62]
    21 13 17 18 0 390 [1160,1161,1162,1164,1166,1168,1170,1172,1174,1176,1178,1180,1183,1186,1189,1192,1196,1199]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [13,14,15,16,17,18,19,20,21,23,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] (by decide +kernel) (by apply splitCells 49 [36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1174 [1160,1161,1162,1164,1166,1168,1170,1172,1174] [1176,1178,1180,1183,1186,1189,1192,1196,1199] (by apply splitDual 1164 [1160,1161,1162,1164] [1166,1168,1170,1172,1174] <;> decide +kernel) (by apply splitDual 1183 [1176,1178,1180,1183] [1186,1189,1192,1196,1199] <;> decide +kernel))

end JSP233.TwinWindow

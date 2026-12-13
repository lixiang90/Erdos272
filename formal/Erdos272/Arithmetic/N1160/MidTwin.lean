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

private def rows19 : List Row :=
  [mark 39 1 20,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 5,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 62 1 7,mark 27 2 11,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 7,mark 20 3 23,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 8,mark 18 4 3,mark 19 4 2,
   pin 225 4 290]
private def layer19 : List Row :=
  [mark 55 1 38,mark 61 1 60]
theorem band19 : FiniteCuts19227.Band 19 19 1160 1199 :=
  dualBands (h:=1415) rows19 layer19 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62]
    18 12 15 16 0 611 [1161,1163,1165,1167,1170,1172,1175,1178,1181,1184,1188,1192,1196,1199]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] (by decide +kernel) (by apply splitCells 48 [33,34,35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1175 [1161,1163,1165,1167,1170,1172,1175] [1178,1181,1184,1188,1192,1196,1199] (by apply splitDual 1165 [1161,1163,1165] [1167,1170,1172,1175] <;> decide +kernel) (by apply splitDual 1184 [1178,1181,1184] [1188,1192,1196,1199] <;> decide +kernel))

private def rows20 : List Row :=
  [mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 56 1 20,mark 57 1 35,mark 59 1 39,mark 62 1 9,
   mark 29 2 4,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 8,mark 23 3 11,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 29,mark 19 4 19,mark 20 4 6,
   mark 21 4 11,mark 22 4 9,mark 23 4 15,pin 225 5 207]
private def layer20 : List Row :=
  [mark 40 1 4,mark 41 1 48,mark 54 1 9,mark 55 1 42,
   mark 58 1 27,mark 59 1 32,mark 61 1 60]
theorem band20 : FiniteCuts19227.Band 20 20 1160 1199 :=
  dualBands (h:=1335) rows20 layer20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62]
    19 12 15 16 0 445 [1160,1161,1162,1164,1166,1168,1170,1172,1174,1176,1178,1180,1183,1186,1189,1192,1195,1198,1199]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] (by decide +kernel) (by apply splitCells 48 [33,34,35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1174 [1160,1161,1162,1164,1166,1168,1170,1172,1174] [1176,1178,1180,1183,1186,1189,1192,1195,1198,1199] (by apply splitDual 1164 [1160,1161,1162,1164] [1166,1168,1170,1172,1174] <;> decide +kernel) (by apply splitDual 1186 [1176,1178,1180,1183,1186] [1189,1192,1195,1198,1199] <;> decide +kernel))

end JSP233.TwinWindow

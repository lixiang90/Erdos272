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

private def rows23 : List Row :=
  [mark 43 1 43,mark 45 1 21,mark 47 1 53,mark 49 1 46,
   mark 51 1 32,mark 52 1 22,mark 54 1 9,mark 55 1 42,
   mark 59 1 45,mark 63 1 11,mark 27 3 4,mark 28 3 10,
   mark 29 3 33,mark 31 3 30,mark 32 3 13,mark 24 4 17,
   mark 25 4 20,mark 26 4 11,mark 27 4 15,mark 22 5 9,
   mark 23 5 13,pin 225 5 24,pin 225 6 123]
private def layer23 : List Row :=
  [mark 44 1 18,mark 46 1 21,mark 48 1 8,mark 50 1 15,
   mark 53 1 60,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 25,mark 61 1 60,mark 62 1 29,mark 32 2 4,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 48,mark 42 2 1]
theorem band23 : FiniteCuts19227.Band 23 23 1160 1199 :=
  dualBands (h:=1305) rows23 layer23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    22 12 16 18 8 324 [1160,1161,1163,1165,1167,1170,1173,1176,1179,1182,1185,1188,1192,1196,1199]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] (by decide +kernel) (by apply splitCells 49 [34,35,36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1173 [1160,1161,1163,1165,1167,1170,1173] [1176,1179,1182,1185,1188,1192,1196,1199] (by apply splitDual 1163 [1160,1161,1163] [1165,1167,1170,1173] <;> decide +kernel) (by apply splitDual 1185 [1176,1179,1182,1185] [1188,1192,1196,1199] <;> decide +kernel))

private def rows24 : List Row :=
  [mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 50 1 15,mark 51 1 32,mark 54 1 9,mark 55 1 42,
   mark 57 1 24,mark 61 1 60,mark 63 1 33,mark 37 2 13,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 31,mark 28 3 10,mark 29 3 33,
   mark 31 3 22,mark 32 3 16,mark 33 3 19,mark 34 3 1,
   mark 26 4 31,mark 27 4 19,mark 23 5 34,mark 24 5 4,
   pin 225 6 143]
private def layer24 : List Row :=
  [mark 43 1 12,mark 44 1 18,mark 49 1 46,mark 52 1 22,
   mark 53 1 60,mark 56 1 20,mark 57 1 11,mark 58 1 27,
   mark 59 1 70,mark 62 1 29,mark 64 1 32,mark 65 1 25,
   mark 34 2 14,mark 35 2 28,mark 36 2 6,mark 37 2 24,
   mark 31 3 9]
theorem band24 : FiniteCuts19227.Band 24 24 1160 1199 :=
  dualBands (h:=1380) rows24 layer24 [14,15,16,17,18,19,20,21,23,24,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    22 12 17 19 0 319 [1160,1161,1162,1164,1166,1168,1170,1172,1175,1178,1181,1184,1188,1192,1197,1199]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 37 [14,15,16,17,18,19,20,21,23,24,26,27,28,29,31,32,33,34,35,36] [37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 51 [37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1172 [1160,1161,1162,1164,1166,1168,1170,1172] [1175,1178,1181,1184,1188,1192,1197,1199] (by apply splitDual 1164 [1160,1161,1162,1164] [1166,1168,1170,1172] <;> decide +kernel) (by apply splitDual 1184 [1175,1178,1181,1184] [1188,1192,1197,1199] <;> decide +kernel))

end JSP233.TwinWindow

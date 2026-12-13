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
theorem band30 : FiniteCuts19227.Band 30 32 1160 1199 :=
  bands (h:=1200) rows30 [] [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    30 8 14 849 30 [1182,1199]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 40 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39] [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows33 : List Row :=
  [mark 48 1 3,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 59,mark 66 1 5,mark 67 1 22,mark 40 2 7,
   mark 41 2 48,mark 42 2 1,mark 43 2 43,mark 44 2 18,
   mark 45 2 21,mark 46 2 21,mark 47 2 53,mark 48 2 6,
   mark 37 3 27,mark 38 3 17,mark 39 3 26,mark 40 3 6,
   mark 34 4 12,mark 35 4 28,mark 36 4 6,mark 37 4 10,
   mark 32 5 2,mark 33 5 19,mark 34 5 4,mark 32 6 15,
   pin 225 5 2]
theorem band33 : FiniteCuts19227.Band 33 37 1160 1199 :=
  bands (h:=1300) rows33 [] [19,21,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67]
    33 3 18 1238 2 [1188,1199]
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
theorem band38 : FiniteCuts19227.Band 38 44 1160 1199 :=
  bands (h:=1350) rows38 [] [26,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68]
    38 38 38 1349 0 [1191,1199]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 49 [26,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows45 : List Row :=
  [mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 31]
theorem band45 : FiniteCuts19227.Band 45 88 1160 1199 :=
  bands (h:=1020) rows45 [] [36,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    45 45 45 1020 0 [1166,1173,1181,1189,1198,1199]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows89 : List Row :=
  []
theorem band89 : FiniteCuts19227.Band 89 97 1160 1199 :=
  bands (h:=1000) rows89 [] [83]
    89 89 89 1000 0 [1160,1161,1162,1164,1166,1168,1170,1172,1175,1178,1181,1185,1189,1194,1199]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by apply splitFees 1170 [1160,1161,1162,1164,1166,1168,1170] [1172,1175,1178,1181,1185,1189,1194,1199] <;> decide +kernel)

private def rows98 : List Row :=
  []
theorem band98 : FiniteCuts19227.Band 98 98 1176 1199 :=
  bands (h:=1000) rows98 [] [92]
    98 1 1 1000 0 [1177,1179,1181,1184,1187,1190,1194,1198,1199]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by apply splitFees 1184 [1177,1179,1181,1184] [1187,1190,1194,1198,1199] <;> decide +kernel)

private def rows99 : List Row :=
  []
theorem band99 : FiniteCuts19227.Band 99 99 1188 1199 :=
  bands (h:=1000) rows99 [] [93]
    99 1 1 1000 0 [1189,1191,1194,1197,1199]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end JSP233.TwinWindow

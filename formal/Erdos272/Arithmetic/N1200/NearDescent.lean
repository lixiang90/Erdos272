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

private def rows25 : List Row :=
  [mark 47 1 53,mark 53 1 60,mark 57 1 4,mark 59 1 70,
   mark 61 1 60,mark 42 2 1,mark 43 2 24,mark 44 2 15,
   mark 31 3 30,mark 32 3 16,mark 33 3 3,mark 34 3 15,
   mark 35 3 16,mark 28 4 29,mark 29 4 33,mark 25 5 20,
   mark 26 5 6,mark 24 6 4,pin 225 6 125]
private def layer25 : List Row :=
  [mark 44 1 3,mark 45 1 21,mark 46 1 21,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 32,
   mark 58 1 27,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 12,mark 35 2 12,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 43 2 20,mark 27 3 6,mark 33 3 17]
theorem band25 : FiniteCuts19227.Band 25 25 1200 1263 :=
  dualBands (h:=1350) rows25 layer25 [15,16,17,18,19,20,21,22,23,25,26,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    23 12 17 19 0 271 [1205,1212,1219,1227,1236,1245,1255,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 38 [15,16,17,18,19,20,21,22,23,25,26,28,29,31,32,33,34,35,36,37] [38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 52 [38,39,40,41,43,44,45,46,47,48,49,50,51] [52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitDual 1227 [1205,1212,1219,1227] [1236,1245,1255,1263] <;> decide +kernel)

private def rows26 : List Row :=
  [mark 49 1 46,mark 51 1 11,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 57 1 35,mark 63 1 33,mark 64 1 14,
   mark 43 2 17,mark 30 4 8,mark 31 4 30,mark 27 5 34,
   pin 225 6 105]
private def layer26 : List Row :=
  [mark 43 1 11,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 50 1 15,mark 51 1 22,
   mark 52 1 22,mark 56 1 20,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 35 2 13,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 48,mark 42 2 1,mark 43 2 16,mark 28 3 10,
   mark 29 3 25,mark 32 3 16,mark 33 3 19,mark 34 3 15,
   mark 35 3 15,mark 26 4 16]
theorem band26 : FiniteCuts19227.Band 26 26 1200 1263 :=
  dualBands (h:=1300) rows26 layer26 [15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    24 11 17 19 32 223 [1210,1221,1233,1246,1260,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 37 [15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,35,36] [37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 51 [37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows27 : List Row :=
  [mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 54 1 9,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,mark 64 1 28,mark 43 2 31,mark 44 2 18,
   mark 45 2 1,mark 31 4 20,mark 29 5 33,mark 26 6 4,
   pin 225 6 92]
private def layer27 : List Row :=
  [mark 45 1 20,mark 46 1 21,mark 47 1 53,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 61 1 1,mark 35 2 6,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 48,mark 42 2 1,mark 43 2 12,mark 30 3 1,
   mark 31 3 10,mark 32 3 16,mark 33 3 19,mark 34 3 15,
   mark 35 3 23,mark 28 4 36]
theorem band27 : FiniteCuts19227.Band 27 27 1200 1263 :=
  dualBands (h:=1300) rows27 layer27 [16,17,18,19,20,21,22,23,24,25,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    25 12 17 19 151 192 [1212,1225,1240,1256,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 39 [16,17,18,19,20,21,22,23,24,25,28,29,31,32,33,34,35,36,37,38] [39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 52 [39,40,41,43,44,45,46,47,48,49,50,51] [52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows28 : List Row :=
  [mark 50 1 15,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 57 1 35,mark 58 1 1,mark 59 1 70,
   mark 61 1 60,mark 63 1 33,mark 64 1 32,mark 65 1 33,
   mark 43 2 28,mark 44 2 18,mark 45 2 17,mark 31 5 36,
   mark 27 6 10,mark 27 7 1,pin 225 6 80]
private def layer28 : List Row :=
  [mark 45 1 5,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 51 1 32,mark 56 1 20,mark 58 1 27,
   mark 62 1 29,mark 37 2 20,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 48,mark 42 2 1,mark 43 2 15,
   mark 27 3 6,mark 32 3 16,mark 33 3 19,mark 34 3 15,
   mark 35 3 28,mark 36 3 6,mark 37 3 17,mark 30 4 42]
theorem band28 : FiniteCuts19227.Band 28 28 1200 1263 :=
  dualBands (h:=1325) rows28 layer28 [17,18,19,20,21,22,23,25,26,27,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    26 11 16 19 251 165 [1214,1230,1248,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 40 [17,18,19,20,21,22,23,25,26,27,30,31,32,33,34,35,36,37,38,39] [40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 53 [40,41,43,44,45,46,47,48,49,50,51,52] [53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows29 : List Row :=
  [mark 49 1 26,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 31,
   mark 37 2 6,mark 38 2 17,mark 43 2 40,mark 44 2 18,
   mark 46 2 14,mark 37 3 17,mark 32 5 16,mark 33 5 3,
   mark 29 6 14,mark 28 7 6,pin 225 6 57]
private def layer29 : List Row :=
  [mark 46 1 8,mark 47 1 53,mark 48 1 8,mark 49 1 20,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 4,mark 45 2 21,mark 33 3 9,mark 34 3 15,
   mark 35 3 28,mark 36 3 6,mark 37 3 14,mark 31 4 54,
   mark 33 4 7]
theorem band29 : FiniteCuts19227.Band 29 29 1200 1263 :=
  dualBands (h:=1300) rows29 layer29 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    27 10 15 19 446 115 [1221,1245,1263]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 38 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37] [38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 52 [38,39,40,41,43,44,45,46,47,48,49,50,51] [52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

end JSP233.DescentWindow

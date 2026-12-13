module

public import Erdos272.Certificates.N1120.JointBands
public import Erdos272.Certificates.N1160.TwinBands

@[expose] public section
namespace JSP233.JointWindow
open RowWindow (Row)
open Width1360Window (bands splitFees)
open TwinWindow (dualBands splitDual)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25 : List Row :=
  [mark 46 1 21,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 51,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 58,mark 43 2 4,
   mark 28 4 38,mark 29 4 17,mark 25 5 20,mark 26 5 2,
   mark 24 6 4,pin 225 6 104]
private def layer25 : List Row :=
  [mark 43 1 28,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 48 1 8,mark 53 1 10,mark 54 1 9,mark 55 1 42,
   mark 34 2 6,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 11,mark 29 3 16,mark 31 3 30,
   mark 32 3 16,mark 33 3 19,mark 34 3 10]
theorem band25 : FiniteCuts19227.Band 25 25 1120 1159 :=
  jointBands (h:=1220) rows25 layer25 [15,16,17,18,19,20,21,22,23,24,25,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    24 18 [419,621,823,975,1016,1023] [17,25] [1121,1123,1125,1128,1131,1134,1137,1140,1144,1148,1152,1156,1159]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 38 [15,16,17,18,19,20,21,22,23,24,25,28,29,31,32,33,34,35,36,37] [38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 50 [38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitJoint 1134 [1121,1123,1125,1128,1131,1134] [1137,1140,1144,1148,1152,1156,1159] <;> decide +kernel)

private def rows26 : List Row :=
  [mark 49 1 46,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 57 1 35,mark 63 1 23,mark 64 1 14,mark 43 2 4,
   mark 31 4 28,mark 27 5 24,mark 28 5 10,pin 225 6 105]
private def layer26 : List Row :=
  [mark 43 1 11,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 56 1 20,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 63 1 11,mark 35 2 14,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 48,mark 42 2 1,mark 43 2 29,
   mark 29 3 33,mark 31 3 2,mark 32 3 16,mark 33 3 19,
   mark 34 3 15,mark 35 3 15,mark 26 4 26]
theorem band26 : FiniteCuts19227.Band 26 26 1120 1159 :=
  dualBands (h:=1300) rows26 layer26 [15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    24 11 17 19 6 227 [1124,1130,1136,1143,1151,1159]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 37 [15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,35,36] [37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 51 [37,38,39,40,41,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows27 : List Row :=
  [mark 49 1 46,mark 50 1 15,mark 54 1 9,mark 58 1 27,
   mark 59 1 70,mark 61 1 58,mark 62 1 29,mark 63 1 33,
   mark 64 1 28,mark 43 2 27,mark 44 2 18,mark 45 2 1,
   mark 31 4 20,mark 29 5 33,mark 26 6 4,pin 225 6 92]
private def layer27 : List Row :=
  [mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 61 1 2,mark 35 2 5,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 48,mark 42 2 1,mark 43 2 16,
   mark 31 3 11,mark 32 3 16,mark 33 3 19,mark 34 3 15,
   mark 35 3 23,mark 28 4 36,mark 29 4 1]
theorem band27 : FiniteCuts19227.Band 27 27 1120 1159 :=
  dualBands (h:=1300) rows27 layer27 [16,17,18,19,20,21,22,23,24,25,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    25 12 17 19 138 195 [1126,1134,1143,1152,1159]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 39 [16,17,18,19,20,21,22,23,24,25,28,29,31,32,33,34,35,36,37,38] [39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 52 [39,40,41,43,44,45,46,47,48,49,50,51] [52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows28 : List Row :=
  [mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 57 1 35,mark 58 1 8,mark 59 1 70,mark 61 1 60,
   mark 63 1 33,mark 64 1 32,mark 65 1 33,mark 43 2 25,
   mark 44 2 18,mark 45 2 17,mark 31 5 36,mark 27 6 10,
   mark 27 7 1,pin 225 6 80]
private def layer28 : List Row :=
  [mark 45 1 5,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 56 1 20,
   mark 58 1 20,mark 62 1 29,mark 37 2 19,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 18,mark 27 3 6,mark 32 3 16,mark 33 3 19,
   mark 34 3 15,mark 35 3 28,mark 36 3 6,mark 37 3 17,
   mark 30 4 42]
theorem band28 : FiniteCuts19227.Band 28 28 1120 1159 :=
  dualBands (h:=1325) rows28 layer28 [17,18,19,20,21,22,23,25,26,27,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    26 11 16 19 242 167 [1126,1134,1144,1155,1159]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 40 [17,18,19,20,21,22,23,25,26,27,30,31,32,33,34,35,36,37,38,39] [40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 53 [40,41,43,44,45,46,47,48,49,50,51,52] [53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows29 : List Row :=
  [mark 49 1 19,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 31,
   mark 37 2 6,mark 38 2 17,mark 43 2 38,mark 44 2 18,
   mark 46 2 14,mark 37 3 15,mark 32 5 16,mark 33 5 3,
   mark 29 6 14,mark 28 7 6,pin 225 6 57]
private def layer29 : List Row :=
  [mark 46 1 7,mark 47 1 53,mark 48 1 8,mark 49 1 28,
   mark 39 2 26,mark 40 2 12,mark 41 2 48,mark 42 2 1,
   mark 43 2 6,mark 45 2 21,mark 33 3 9,mark 34 3 15,
   mark 35 3 28,mark 36 3 6,mark 37 3 16,mark 31 4 54,
   mark 33 4 7]
theorem band29 : FiniteCuts19227.Band 29 29 1120 1159 :=
  dualBands (h:=1300) rows29 layer29 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    27 10 15 19 436 117 [1134,1151,1159]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 38 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37] [38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 52 [38,39,40,41,43,44,45,46,47,48,49,50,51] [52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

end JSP233.JointWindow

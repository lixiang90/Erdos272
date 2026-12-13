module

public import Erdos272.Certificates.N1120.JointBands
public import Erdos272.Certificates.N1160.TwinBands

@[expose] public section
namespace JSP233.CrossWindow
open JointWindow (jointBands splitJoint)
open RowWindow (Row)
open Width1360Window (bands splitFees)
open TwinWindow (dualBands splitDual)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23 : List Row :=
  [mark 41 1 46,mark 42 1 1,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 32,mark 50 1 15,mark 51 1 32,
   mark 56 1 20,mark 57 1 35,mark 59 1 70,mark 61 1 10,
   mark 27 3 19,mark 28 3 10,mark 29 3 33,mark 31 3 7,
   mark 24 4 38,mark 25 4 20,pin 225 5 136,pin 225 6 15]
private def layer23 : List Row :=
  [mark 43 1 43,mark 47 1 22,mark 48 1 8,mark 49 1 46,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 58 1 27,mark 31 2 21,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 2,
   mark 26 3 11,mark 31 3 4]
theorem band23 : FiniteCuts19227.Band 23 23 1095 1119 :=
  jointBands (h:=1220) rows23 layer23 [13,14,15,16,17,18,19,20,21,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    22 17 [329,614,900,976,994] [14,18,19,20,22,23] [1095,1096,1097,1098,1100,1102,1104,1106,1108,1110,1112,1115,1118,1119]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [13,14,15,16,17,18,19,20,21,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 49 [36,37,38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitJoint 1104 [1095,1096,1097,1098,1100,1102,1104] [1106,1108,1110,1112,1115,1118,1119] (by exact splitJoint 1097 [1095,1096,1097] [1098,1100,1102,1104] (by decide +kernel) (by apply splitJoint 1100 [1098,1100] [1102,1104] <;> decide +kernel)) (by exact splitJoint 1110 [1106,1108,1110] [1112,1115,1118,1119] (by decide +kernel) (by apply splitJoint 1115 [1112,1115] [1118,1119] <;> decide +kernel)))

private def rows24 : List Row :=
  [mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 49 1 46,mark 51 1 32,mark 52 1 22,mark 55 1 10,
   mark 56 1 20,mark 59 1 70,mark 61 1 46,mark 28 3 10,
   mark 29 3 23,mark 26 4 27,mark 27 4 15,mark 23 5 25,
   mark 24 5 4,mark 25 5 4,pin 225 6 116]
private def layer24 : List Row :=
  [mark 41 1 13,mark 42 1 1,mark 46 1 21,mark 48 1 8,
   mark 50 1 15,mark 53 1 60,mark 54 1 9,mark 55 1 32,
   mark 57 1 35,mark 58 1 27,mark 33 2 17,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 36,mark 27 3 4,
   mark 29 3 11,mark 31 3 30,mark 32 3 16,mark 33 3 2]
theorem band24 : FiniteCuts19227.Band 24 24 1095 1119 :=
  jointBands (h:=1220) rows24 layer24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    23 18 [387,619,851,975,1011] [14,18,20,24] [1096,1099,1102,1105,1108,1112,1116,1119]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 48 [35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitJoint 1105 [1096,1099,1102,1105] [1108,1112,1116,1119] <;> decide +kernel)

end JSP233.CrossWindow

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

private def rows22 : List Row :=
  [mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 9,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 58 1 27,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 33,mark 31 3 6,mark 23 4 39,mark 24 4 4,
   mark 21 5 6,pin 225 5 164]
private def layer22 : List Row :=
  [mark 39 1 3,mark 40 1 12,mark 41 1 48,mark 45 1 21,
   mark 49 1 38,mark 50 1 15,mark 51 1 32,mark 56 1 20,
   mark 57 1 35,mark 59 1 68,mark 31 2 25,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 23]
theorem band22 : FiniteCuts19227.Band 22 22 1120 1159 :=
  jointBands (h:=1220) rows22 layer22 [13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    21 17 [316,627,914,975] [14,17,18,19,21,22] [1121,1122,1124,1126,1128,1130,1132,1134,1136,1139,1142,1145,1148,1152,1155,1158,1159]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 48 [35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitJoint 1134 [1121,1122,1124,1126,1128,1130,1132,1134] [1136,1139,1142,1145,1148,1152,1155,1158,1159] (by exact splitJoint 1126 [1121,1122,1124,1126] [1128,1130,1132,1134] (by apply splitJoint 1122 [1121,1122] [1124,1126] <;> decide +kernel) (by apply splitJoint 1130 [1128,1130] [1132,1134] <;> decide +kernel)) (by exact splitJoint 1145 [1136,1139,1142,1145] [1148,1152,1155,1158,1159] (by apply splitJoint 1139 [1136,1139] [1142,1145] <;> decide +kernel) (by apply splitJoint 1152 [1148,1152] [1155,1158,1159] <;> decide +kernel)))

end JSP233.JointWindow

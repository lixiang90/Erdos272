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

private def rows21 : List Row :=
  [mark 40 1 1,mark 43 1 43,mark 44 1 18,mark 49 1 46,
   mark 53 1 60,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 59 1 47,mark 35 2 28,mark 25 3 16,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 31,mark 21 4 13,
   mark 22 4 9,mark 23 4 25,mark 24 4 4,mark 25 4 4,
   mark 20 5 4,pin 225 5 182]
private def layer21 : List Row :=
  [mark 41 1 48,mark 42 1 1,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 54 1 9,mark 58 1 27,mark 59 1 23,
   mark 61 1 20,mark 29 2 3,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12]
theorem band21 : FiniteCuts19227.Band 21 21 1120 1159 :=
  jointBands (h:=1260) rows21 layer21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    20 17 [328,659,944] [13,15,17,18,20,21] [1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1132,1134,1136,1138,1140,1142,1144,1146,1148,1151,1153,1155,1158,1159]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 48 [34,35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitJoint 1132 [1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1132] [1134,1136,1138,1140,1142,1144,1146,1148,1151,1153,1155,1158,1159] (by exact splitJoint 1125 [1120,1121,1122,1123,1124,1125] [1126,1127,1128,1129,1130,1132] (by apply splitJoint 1122 [1120,1121,1122] [1123,1124,1125] <;> decide +kernel) (by apply splitJoint 1128 [1126,1127,1128] [1129,1130,1132] <;> decide +kernel)) (by exact splitJoint 1144 [1134,1136,1138,1140,1142,1144] [1146,1148,1151,1153,1155,1158,1159] (by apply splitJoint 1138 [1134,1136,1138] [1140,1142,1144] <;> decide +kernel) (by exact splitJoint 1151 [1146,1148,1151] [1153,1155,1158,1159] (by decide +kernel) (by apply splitJoint 1155 [1153,1155] [1158,1159] <;> decide +kernel))))

end JSP233.JointWindow

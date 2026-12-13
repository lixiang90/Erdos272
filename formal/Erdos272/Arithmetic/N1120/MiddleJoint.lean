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

private def rows20 : List Row :=
  [mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 49 1 20,mark 52 1 22,mark 53 1 60,
   mark 56 1 20,mark 57 1 35,mark 59 1 70,mark 62 1 13,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 16,mark 39 2 26,mark 23 3 10,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 30,mark 19 4 19,mark 20 4 6,mark 21 4 11,
   mark 22 4 9,mark 23 4 15,pin 225 5 208]
private def layer20 : List Row :=
  [mark 40 1 3,mark 41 1 48,mark 42 1 1,mark 48 1 8,
   mark 49 1 27,mark 50 1 15,mark 51 1 32,mark 54 1 9,
   mark 55 1 42,mark 58 1 27,mark 61 1 60,mark 29 2 3,
   mark 31 2 30,mark 32 2 16,mark 37 2 21,mark 38 2 17,
   mark 40 2 9]
theorem band20 : FiniteCuts19227.Band 20 20 1120 1159 :=
  jointBands (h:=1340) rows20 layer20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62]
    19 16 [397,797,1005] [13,16,17,19,20] [1120,1121,1122,1123,1124,1125,1126,1128,1130,1132,1134,1136,1138,1140,1142,1144,1147,1150,1153,1156,1159]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] (by decide +kernel) (by apply splitCells 48 [33,34,35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitJoint 1132 [1120,1121,1122,1123,1124,1125,1126,1128,1130,1132] [1134,1136,1138,1140,1142,1144,1147,1150,1153,1156,1159] (by exact splitJoint 1124 [1120,1121,1122,1123,1124] [1125,1126,1128,1130,1132] (by apply splitJoint 1121 [1120,1121] [1122,1123,1124] <;> decide +kernel) (by apply splitJoint 1126 [1125,1126] [1128,1130,1132] <;> decide +kernel)) (by exact splitJoint 1142 [1134,1136,1138,1140,1142] [1144,1147,1150,1153,1156,1159] (by apply splitJoint 1136 [1134,1136] [1138,1140,1142] <;> decide +kernel) (by apply splitJoint 1150 [1144,1147,1150] [1153,1156,1159] <;> decide +kernel)))

end JSP233.JointWindow

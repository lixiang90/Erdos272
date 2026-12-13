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

private def rows19 : List Row :=
  [mark 38 1 7,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 46 1 21,mark 47 1 53,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 53 1 33,mark 54 1 9,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 27,mark 27 2 16,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 10,
   mark 20 3 24,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 3,
   mark 18 4 3,mark 19 4 2,pin 225 4 276]
private def layer19 : List Row :=
  [mark 39 1 26,mark 44 1 18,mark 45 1 21,mark 48 1 8,
   mark 52 1 22,mark 53 1 28,mark 55 1 42]
theorem band19 : FiniteCuts19227.Band 19 19 1120 1159 :=
  jointBands (h:=1362) rows19 layer19 [11,12,13,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    18 15 [515,907,1021] [14,16,18,19] [1120,1121,1122,1123,1124,1125,1126,1127,1128,1130,1132,1134,1136,1138,1140,1142,1144,1147,1150,1153,1156,1159]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [33,34,35,36,37,38,39,40,41,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitJoint 1132 [1120,1121,1122,1123,1124,1125,1126,1127,1128,1130,1132] [1134,1136,1138,1140,1142,1144,1147,1150,1153,1156,1159] (by exact splitJoint 1124 [1120,1121,1122,1123,1124] [1125,1126,1127,1128,1130,1132] (by decide +kernel) (by apply splitJoint 1127 [1125,1126,1127] [1128,1130,1132] <;> decide +kernel)) (by exact splitJoint 1142 [1134,1136,1138,1140,1142] [1144,1147,1150,1153,1156,1159] (by decide +kernel) (by apply splitJoint 1150 [1144,1147,1150] [1153,1156,1159] <;> decide +kernel)))

end JSP233.JointWindow

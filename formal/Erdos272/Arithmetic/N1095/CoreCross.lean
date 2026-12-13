module

public import Erdos272.Certificates.N1095.CrossBands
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

private def rows21 : List Row :=
  [mark 40 1 10,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 51 1 32,mark 56 1 11,mark 59 1 70,mark 37 2 23,
   mark 39 2 26,mark 24 3 1,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 25,mark 21 4 17,
   mark 22 4 9,mark 23 4 25,mark 24 4 3,mark 19 5 4,
   pin 225 5 178]
private def layer21 : List Row :=
  [mark 45 1 21,mark 49 1 46,mark 50 1 15,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 9,
   mark 57 1 35,mark 58 1 27,mark 61 1 4,mark 29 2 8,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 14,mark 38 2 17,
   mark 40 2 2]
theorem band21 : FiniteCuts19227.Band 21 21 1095 1119 :=
  crossBands (h:=1241) rows21 layer21 [13,14,15,16,17,18,19,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    20 17 [329,671,930] [13,16,17,18,19,20,21] [1095,1096,1097,1098,1099,1100,1101,1102,1104,1105,1106,1108,1110,1112,1114,1116,1118,1119]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [13,14,15,16,17,18,19,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 48 [35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCross 1104 [1095,1096,1097,1098,1099,1100,1101,1102,1104] [1105,1106,1108,1110,1112,1114,1116,1118,1119] (by exact splitCross 1098 [1095,1096,1097,1098] [1099,1100,1101,1102,1104] (by exact splitCross 1096 [1095,1096] [1097,1098] (by apply splitCross 1095 [1095] [1096] <;> decide +kernel) (by apply splitCross 1097 [1097] [1098] <;> decide +kernel)) (by exact splitCross 1100 [1099,1100] [1101,1102,1104] (by apply splitCross 1099 [1099] [1100] <;> decide +kernel) (by exact splitCross 1101 [1101] [1102,1104] (by decide +kernel) (by apply splitCross 1102 [1102] [1104] <;> decide +kernel)))) (by exact splitCross 1110 [1105,1106,1108,1110] [1112,1114,1116,1118,1119] (by exact splitCross 1106 [1105,1106] [1108,1110] (by apply splitCross 1105 [1105] [1106] <;> decide +kernel) (by apply splitCross 1108 [1108] [1110] <;> decide +kernel)) (by exact splitCross 1114 [1112,1114] [1116,1118,1119] (by apply splitCross 1112 [1112] [1114] <;> decide +kernel) (by exact splitCross 1116 [1116] [1118,1119] (by decide +kernel) (by apply splitCross 1118 [1118] [1119] <;> decide +kernel)))))

end JSP233.CrossWindow

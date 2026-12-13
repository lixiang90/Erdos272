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

private def rows20 : List Row :=
  [mark 39 1 6,mark 41 1 48,mark 42 1 1,mark 43 1 6,
   mark 44 1 18,mark 47 1 53,mark 48 1 8,mark 50 1 15,
   mark 52 1 22,mark 53 1 60,mark 58 1 27,mark 59 1 70,
   mark 61 1 37,mark 32 2 16,mark 35 2 28,mark 37 2 36,
   mark 38 2 2,mark 23 3 14,mark 24 3 4,mark 25 3 20,
   mark 26 3 11,mark 27 3 19,mark 28 3 10,mark 29 3 22,
   mark 19 4 21,mark 20 4 6,mark 21 4 11,mark 22 4 9,
   mark 23 4 11,pin 225 5 199]
private def layer20 : List Row :=
  [mark 40 1 12,mark 43 1 38,mark 45 1 21,mark 46 1 21,
   mark 49 1 46,mark 51 1 32,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 29 2 11,mark 31 2 30,
   mark 33 2 19,mark 34 2 15,mark 36 2 6,mark 38 2 15,
   mark 39 2 20]
theorem band20 : FiniteCuts19227.Band 20 20 1095 1119 :=
  crossBands (h:=1295) rows20 layer20 [12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    19 16 [371,747,971] [13,16,17,18,19,20] [1095,1096,1097,1098,1100,1102,1104,1106,1108,1110,1112,1114,1116,1119]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 48 [34,35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCross 1104 [1095,1096,1097,1098,1100,1102,1104] [1106,1108,1110,1112,1114,1116,1119] (by exact splitCross 1097 [1095,1096,1097] [1098,1100,1102,1104] (by exact splitCross 1095 [1095] [1096,1097] (by decide +kernel) (by apply splitCross 1096 [1096] [1097] <;> decide +kernel)) (by exact splitCross 1100 [1098,1100] [1102,1104] (by apply splitCross 1098 [1098] [1100] <;> decide +kernel) (by apply splitCross 1102 [1102] [1104] <;> decide +kernel))) (by exact splitCross 1110 [1106,1108,1110] [1112,1114,1116,1119] (by exact splitCross 1106 [1106] [1108,1110] (by decide +kernel) (by apply splitCross 1108 [1108] [1110] <;> decide +kernel)) (by exact splitCross 1114 [1112,1114] [1116,1119] (by apply splitCross 1112 [1112] [1114] <;> decide +kernel) (by apply splitCross 1116 [1116] [1119] <;> decide +kernel))))

end JSP233.CrossWindow

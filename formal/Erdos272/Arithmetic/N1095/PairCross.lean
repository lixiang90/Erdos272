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

private def rows22 : List Row :=
  [mark 39 1 12,mark 40 1 12,mark 42 1 1,mark 45 1 21,
   mark 47 1 53,mark 49 1 46,mark 50 1 15,mark 52 1 22,
   mark 53 1 49,mark 54 1 9,mark 56 1 20,mark 59 1 45,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 30,mark 31 3 2,mark 23 4 40,mark 24 4 2,
   mark 21 5 6,pin 225 5 158]
private def layer22 : List Row :=
  [mark 41 1 48,mark 43 1 43,mark 44 1 18,mark 46 1 21,
   mark 48 1 8,mark 51 1 32,mark 53 1 12,mark 55 1 42,
   mark 57 1 35,mark 58 1 27,mark 31 2 29,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 14,mark 24 3 2,
   mark 29 3 3]
theorem band22 : FiniteCuts19227.Band 22 22 1095 1119 :=
  crossBands (h:=1192) rows22 layer22 [13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    21 17 [308,613,888,953] [14,18,19,20,21,22] [1096,1098,1100,1102,1104,1106,1108,1110,1112,1115,1118,1119]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 48 [35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCross 1106 [1096,1098,1100,1102,1104,1106] [1108,1110,1112,1115,1118,1119] (by exact splitCross 1100 [1096,1098,1100] [1102,1104,1106] (by exact splitCross 1096 [1096] [1098,1100] (by decide +kernel) (by apply splitCross 1098 [1098] [1100] <;> decide +kernel)) (by exact splitCross 1102 [1102] [1104,1106] (by decide +kernel) (by apply splitCross 1104 [1104] [1106] <;> decide +kernel))) (by exact splitCross 1112 [1108,1110,1112] [1115,1118,1119] (by exact splitCross 1108 [1108] [1110,1112] (by decide +kernel) (by apply splitCross 1110 [1110] [1112] <;> decide +kernel)) (by exact splitCross 1115 [1115] [1118,1119] (by decide +kernel) (by apply splitCross 1118 [1118] [1119] <;> decide +kernel))))

end JSP233.CrossWindow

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

private def rows19 : List Row :=
  [mark 39 1 15,mark 42 1 1,mark 43 1 43,mark 44 1 3,
   mark 45 1 21,mark 47 1 53,mark 48 1 8,mark 50 1 15,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 62 1 4,mark 29 2 22,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 11,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 3 2,
   mark 17 4 18,mark 18 4 3,mark 19 4 19,pin 225 4 99,
   pin 225 5 142]
private def layer19 : List Row :=
  [mark 40 1 12,mark 41 1 48,mark 44 1 16,mark 46 1 21,
   mark 49 1 46,mark 51 1 32,mark 61 1 60,mark 28 2 9,
   mark 29 2 12]
theorem band19 : FiniteCuts19227.Band 19 19 1095 1119 :=
  crossBands (h:=1364) rows19 layer19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62]
    18 15 [445,888,1023] [13,15,16,17,18,19] [1095,1096,1098,1100,1102,1104,1106,1108,1110,1112,1115,1118,1119]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] (by decide +kernel) (by apply splitCells 47 [32,33,34,35,36,37,38,39,40,41,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCross 1104 [1095,1096,1098,1100,1102,1104] [1106,1108,1110,1112,1115,1118,1119] (by exact splitCross 1098 [1095,1096,1098] [1100,1102,1104] (by exact splitCross 1095 [1095] [1096,1098] (by decide +kernel) (by apply splitCross 1096 [1096] [1098] <;> decide +kernel)) (by exact splitCross 1100 [1100] [1102,1104] (by decide +kernel) (by apply splitCross 1102 [1102] [1104] <;> decide +kernel))) (by exact splitCross 1110 [1106,1108,1110] [1112,1115,1118,1119] (by exact splitCross 1106 [1106] [1108,1110] (by decide +kernel) (by apply splitCross 1108 [1108] [1110] <;> decide +kernel)) (by exact splitCross 1115 [1112,1115] [1118,1119] (by apply splitCross 1112 [1112] [1115] <;> decide +kernel) (by apply splitCross 1118 [1118] [1119] <;> decide +kernel))))

end JSP233.CrossWindow

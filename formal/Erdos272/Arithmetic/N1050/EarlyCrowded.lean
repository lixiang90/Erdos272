module

public import Erdos272.Certificates.N1095.CrossBands
public import Erdos272.Certificates.N1120.JointBands
public import Erdos272.Certificates.N1160.TwinBands

@[expose] public section
namespace JSP233.CrowdedWindow
open CrossWindow (crossBands splitCross)
open JointWindow (jointBands splitJoint)
open RowWindow (Row)
open Width1360Window (bands splitFees)
open TwinWindow (dualBands splitDual)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16 : List Row :=
  [mark 39 1 23,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 10,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 27,mark 25 2 5,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 3,mark 15 3 7,
   mark 16 3 8,mark 17 3 18,mark 18 3 3,mark 19 3 19,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 15,pin 225 4 353]
private def layer16 : List Row :=
  [mark 49 1 37]
theorem band16 : FiniteCuts19227.Band 16 16 1050 1094 :=
  dualBands (h:=1560) rows16 layer16 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    15 10 12 13 0 744 [1051,1053,1055,1057,1059,1062,1065,1068,1071,1075,1079,1083,1088,1092,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 47 [29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1065 [1051,1053,1055,1057,1059,1062,1065] [1068,1071,1075,1079,1083,1088,1092,1094] (by apply splitDual 1055 [1051,1053,1055] [1057,1059,1062,1065] <;> decide +kernel) (by apply splitDual 1079 [1068,1071,1075,1079] [1083,1088,1092,1094] <;> decide +kernel))

private def rows17 : List Row :=
  [mark 37 1 1,mark 38 1 17,mark 40 1 12,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 53 1 23,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 25 2 17,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 17 3 31,mark 18 3 3,mark 19 3 19,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 3,mark 15 4 2,pin 225 4 323]
private def layer17 : List Row :=
  [mark 39 1 26,mark 41 1 48,mark 42 1 1,mark 52 1 22,
   mark 53 1 37]
theorem band17 : FiniteCuts19227.Band 17 17 1050 1094 :=
  crossBands (h:=1471) rows17 layer17 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62]
    16 12 [601,980,1103,1107] [13,15,17] [1050,1052,1054,1056,1058,1060,1063,1066,1069,1072,1076,1080,1084,1089,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] (by decide +kernel) (by apply splitCells 47 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCross 1063 [1050,1052,1054,1056,1058,1060,1063] [1066,1069,1072,1076,1080,1084,1089,1094] (by exact splitCross 1054 [1050,1052,1054] [1056,1058,1060,1063] (by decide +kernel) (by apply splitCross 1058 [1056,1058] [1060,1063] <;> decide +kernel)) (by exact splitCross 1076 [1066,1069,1072,1076] [1080,1084,1089,1094] (by apply splitCross 1069 [1066,1069] [1072,1076] <;> decide +kernel) (by apply splitCross 1084 [1080,1084] [1089,1094] <;> decide +kernel)))

end JSP233.CrowdedWindow

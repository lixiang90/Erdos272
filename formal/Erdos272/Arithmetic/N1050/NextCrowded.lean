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

private def rows23 : List Row :=
  [mark 42 1 1,mark 43 1 43,mark 45 1 13,mark 46 1 21,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 53 1 60,
   mark 55 1 42,mark 56 1 20,mark 57 1 32,mark 27 3 19,
   mark 28 3 4,mark 24 4 38,mark 25 4 14,pin 225 5 109,
   pin 225 6 15]
private def layer23 : List Row :=
  [mark 38 1 2,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 44 1 18,mark 45 1 8,mark 47 1 53,mark 51 1 32,
   mark 52 1 22,mark 54 1 9,mark 29 2 9,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 16,mark 25 3 7,
   mark 26 3 11,mark 28 3 6,mark 29 3 25]
theorem band23 : FiniteCuts19227.Band 23 23 1050 1094 :=
  crossBands (h:=1083) rows23 layer23 [13,14,15,16,17,18,19,20,21,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    22 17 [309,545,762,866,884] [15,18,19,20,21,23] [1050,1051,1052,1053,1054,1056,1057,1058,1060,1062,1064,1066,1068,1070,1072,1074,1076,1079,1081,1083,1085,1088,1090,1092,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [13,14,15,16,17,18,19,20,21,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCross 1066 [1050,1051,1052,1053,1054,1056,1057,1058,1060,1062,1064,1066] [1068,1070,1072,1074,1076,1079,1081,1083,1085,1088,1090,1092,1094] (by exact splitCross 1056 [1050,1051,1052,1053,1054,1056] [1057,1058,1060,1062,1064,1066] (by exact splitCross 1052 [1050,1051,1052] [1053,1054,1056] (by exact splitCross 1050 [1050] [1051,1052] (by decide +kernel) (by apply splitCross 1051 [1051] [1052] <;> decide +kernel)) (by exact splitCross 1053 [1053] [1054,1056] (by decide +kernel) (by apply splitCross 1054 [1054] [1056] <;> decide +kernel))) (by exact splitCross 1060 [1057,1058,1060] [1062,1064,1066] (by exact splitCross 1057 [1057] [1058,1060] (by decide +kernel) (by apply splitCross 1058 [1058] [1060] <;> decide +kernel)) (by exact splitCross 1062 [1062] [1064,1066] (by decide +kernel) (by apply splitCross 1064 [1064] [1066] <;> decide +kernel)))) (by exact splitCross 1079 [1068,1070,1072,1074,1076,1079] [1081,1083,1085,1088,1090,1092,1094] (by exact splitCross 1072 [1068,1070,1072] [1074,1076,1079] (by exact splitCross 1068 [1068] [1070,1072] (by decide +kernel) (by apply splitCross 1070 [1070] [1072] <;> decide +kernel)) (by exact splitCross 1074 [1074] [1076,1079] (by decide +kernel) (by apply splitCross 1076 [1076] [1079] <;> decide +kernel))) (by exact splitCross 1085 [1081,1083,1085] [1088,1090,1092,1094] (by exact splitCross 1081 [1081] [1083,1085] (by decide +kernel) (by apply splitCross 1083 [1083] [1085] <;> decide +kernel)) (by exact splitCross 1090 [1088,1090] [1092,1094] (by apply splitCross 1088 [1088] [1090] <;> decide +kernel) (by apply splitCross 1092 [1092] [1094] <;> decide +kernel)))))

private def rows24 : List Row :=
  [mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 51 1 32,mark 52 1 22,mark 53 1 19,mark 54 1 9,
   mark 55 1 42,mark 57 1 35,mark 58 1 8,mark 39 2 13,
   mark 26 4 33,mark 27 4 1,mark 23 5 25,mark 24 5 2,
   pin 225 6 89]
private def layer24 : List Row :=
  [mark 39 1 6,mark 40 1 12,mark 41 1 48,mark 50 1 15,
   mark 53 1 42,mark 56 1 20,mark 31 2 9,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 7,mark 27 3 19,
   mark 28 3 10,mark 29 3 33,mark 31 3 21]
theorem band24 : FiniteCuts19227.Band 24 24 1050 1094 :=
  crossBands (h:=1059) rows24 layer24 [14,15,16,17,18,19,20,21,22,23,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    23 18 [385,552,711,847,877] [14,19,24] [1052,1055,1058,1061,1064,1067,1070,1074,1078,1082,1086,1090,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 37 [14,15,16,17,18,19,20,21,22,23,26,27,28,29,31,32,33,34,35,36] [37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide +kernel) (by apply splitCells 48 [37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCross 1067 [1052,1055,1058,1061,1064,1067] [1070,1074,1078,1082,1086,1090,1094] (by apply splitCross 1058 [1052,1055,1058] [1061,1064,1067] <;> decide +kernel) (by exact splitCross 1078 [1070,1074,1078] [1082,1086,1090,1094] (by decide +kernel) (by apply splitCross 1086 [1082,1086] [1090,1094] <;> decide +kernel)))

end JSP233.CrowdedWindow

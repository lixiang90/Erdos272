module

public import Erdos272.Certificates.N1050.CrowdedBands

@[expose] public section
namespace JSP233.CrowdedWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21to21 : List Row :=
  [mark 41 1 48,mark 42 1 1,mark 44 1 18,mark 47 1 53,
   mark 49 1 46,mark 51 1 32,mark 52 1 22,mark 54 1 9,
   mark 56 1 20,mark 58 1 27,mark 59 1 26,mark 38 2 7,
   mark 39 2 10,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 17,mark 21 4 17,
   mark 22 4 9,mark 23 4 25,mark 19 5 4,pin 225 5 166]
private def layer21to21 : List Row :=
  [mark 39 1 16,mark 40 1 12,mark 43 1 43,mark 45 1 21,
   mark 46 1 21,mark 48 1 8,mark 50 1 15,mark 53 1 60,
   mark 55 1 42,mark 57 1 35,mark 59 1 1,mark 29 2 17,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 11]
private theorem part21to21 : Slice 21 21 16 1050 1094 :=
  slices (h:=1182) rows21to21 layer21to21 [13,14,15,16,17,18,19,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    20 16 [315,609,886,945] [13,16,17,18,19,20,21] [1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1062,1064,1066,1068,1070,1072,1074,1076,1079,1081,1084,1087,1090,1092,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [13,14,15,16,17,18,19,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 47 [35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1064 [1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1062,1064] [1066,1068,1070,1072,1074,1076,1079,1081,1084,1087,1090,1092,1094] (by exact splitCrowded 1055 [1050,1051,1052,1053,1054,1055] [1056,1057,1058,1059,1060,1062,1064] (by exact splitCrowded 1052 [1050,1051,1052] [1053,1054,1055] (by exact splitCrowded 1050 [1050] [1051,1052] (by decide +kernel) (by apply splitCrowded 1051 [1051] [1052] <;> decide +kernel)) (by exact splitCrowded 1053 [1053] [1054,1055] (by decide +kernel) (by apply splitCrowded 1054 [1054] [1055] <;> decide +kernel))) (by exact splitCrowded 1058 [1056,1057,1058] [1059,1060,1062,1064] (by exact splitCrowded 1056 [1056] [1057,1058] (by decide +kernel) (by apply splitCrowded 1057 [1057] [1058] <;> decide +kernel)) (by exact splitCrowded 1060 [1059,1060] [1062,1064] (by apply splitCrowded 1059 [1059] [1060] <;> decide +kernel) (by apply splitCrowded 1062 [1062] [1064] <;> decide +kernel)))) (by exact splitCrowded 1076 [1066,1068,1070,1072,1074,1076] [1079,1081,1084,1087,1090,1092,1094] (by exact splitCrowded 1070 [1066,1068,1070] [1072,1074,1076] (by exact splitCrowded 1066 [1066] [1068,1070] (by decide +kernel) (by apply splitCrowded 1068 [1068] [1070] <;> decide +kernel)) (by exact splitCrowded 1072 [1072] [1074,1076] (by decide +kernel) (by apply splitCrowded 1074 [1074] [1076] <;> decide +kernel))) (by exact splitCrowded 1084 [1079,1081,1084] [1087,1090,1092,1094] (by exact splitCrowded 1079 [1079] [1081,1084] (by decide +kernel) (by apply splitCrowded 1081 [1081] [1084] <;> decide +kernel)) (by exact splitCrowded 1090 [1087,1090] [1092,1094] (by apply splitCrowded 1087 [1087] [1090] <;> decide +kernel) (by apply splitCrowded 1092 [1092] [1094] <;> decide +kernel)))))

private def rows21to22 : List Row :=
  [mark 39 1 16,mark 40 1 12,mark 42 1 1,mark 45 1 21,
   mark 52 1 22,mark 38 2 17,mark 25 3 20,mark 26 3 1,
   mark 20 5 6,pin 225 5 156]
private def layer21to22 : List Row :=
  [mark 39 1 5,mark 41 1 48,mark 43 1 43,mark 44 1 18,
   mark 46 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 36,mark 29 2 6,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 39 2 5,mark 23 3 4,mark 24 3 4,
   mark 26 3 10,mark 27 3 19,mark 28 3 10,mark 29 3 28,
   mark 21 4 11,mark 22 4 9,mark 23 4 21]
private theorem part21to22 : Slice 21 22 20 1050 1094 :=
  slices (h:=1181) rows21to22 layer21to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    21 20 [71] [17,20,21] [1051,1053,1055,1057,1059,1062,1065,1068,1071,1074,1078,1081,1085,1089,1093,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 47 [34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1068 [1051,1053,1055,1057,1059,1062,1065,1068] [1071,1074,1078,1081,1085,1089,1093,1094] (by exact splitCrowded 1057 [1051,1053,1055,1057] [1059,1062,1065,1068] (by apply splitCrowded 1053 [1051,1053] [1055,1057] <;> decide +kernel) (by apply splitCrowded 1062 [1059,1062] [1065,1068] <;> decide +kernel)) (by exact splitCrowded 1081 [1071,1074,1078,1081] [1085,1089,1093,1094] (by apply splitCrowded 1074 [1071,1074] [1078,1081] <;> decide +kernel) (by apply splitCrowded 1089 [1085,1089] [1093,1094] <;> decide +kernel)))

theorem band21 : FiniteCuts19227.Band 21 21 1050 1094 :=
  combine (by decide) (by decide) (by decide) part21to21 part21to22

end JSP233.CrowdedWindow

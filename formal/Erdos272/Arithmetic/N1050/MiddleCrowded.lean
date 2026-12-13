module

public import Erdos272.Certificates.N1050.CrowdedBands

@[expose] public section
namespace JSP233.CrowdedWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20to20 : List Row :=
  [mark 41 1 48,mark 43 1 43,mark 45 1 8,mark 47 1 53,
   mark 49 1 46,mark 51 1 32,mark 54 1 9,mark 55 1 42,
   mark 59 1 70,mark 61 1 9,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 39 2 8,mark 23 3 17,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 16,mark 19 4 22,mark 20 4 6,mark 21 4 11,
   mark 22 4 9,mark 23 4 8,pin 225 5 192]
private def layer20to20 : List Row :=
  [mark 39 1 18,mark 40 1 12,mark 42 1 1,mark 44 1 18,
   mark 45 1 14,mark 46 1 21,mark 48 1 8,mark 50 1 15,
   mark 52 1 22,mark 53 1 60,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 29 2 17,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 36 2 1,mark 37 2 36,mark 38 2 17]
private theorem part20to20 : Slice 20 20 15 1050 1094 :=
  slices (h:=1260) rows20to20 layer20to20 [12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    19 15 [358,704,945,1008] [13,15,16,17,18,19,20] [1050,1051,1052,1053,1054,1056,1057,1058,1060,1062,1064,1066,1068,1070,1072,1074,1077,1080,1083,1086,1089,1092,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 48 [34,35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1064 [1050,1051,1052,1053,1054,1056,1057,1058,1060,1062,1064] [1066,1068,1070,1072,1074,1077,1080,1083,1086,1089,1092,1094] (by exact splitCrowded 1054 [1050,1051,1052,1053,1054] [1056,1057,1058,1060,1062,1064] (by exact splitCrowded 1051 [1050,1051] [1052,1053,1054] (by apply splitCrowded 1050 [1050] [1051] <;> decide +kernel) (by exact splitCrowded 1052 [1052] [1053,1054] (by decide +kernel) (by apply splitCrowded 1053 [1053] [1054] <;> decide +kernel))) (by exact splitCrowded 1058 [1056,1057,1058] [1060,1062,1064] (by exact splitCrowded 1056 [1056] [1057,1058] (by decide +kernel) (by apply splitCrowded 1057 [1057] [1058] <;> decide +kernel)) (by exact splitCrowded 1060 [1060] [1062,1064] (by decide +kernel) (by apply splitCrowded 1062 [1062] [1064] <;> decide +kernel)))) (by exact splitCrowded 1077 [1066,1068,1070,1072,1074,1077] [1080,1083,1086,1089,1092,1094] (by exact splitCrowded 1070 [1066,1068,1070] [1072,1074,1077] (by exact splitCrowded 1066 [1066] [1068,1070] (by decide +kernel) (by apply splitCrowded 1068 [1068] [1070] <;> decide +kernel)) (by exact splitCrowded 1072 [1072] [1074,1077] (by decide +kernel) (by apply splitCrowded 1074 [1074] [1077] <;> decide +kernel))) (by exact splitCrowded 1086 [1080,1083,1086] [1089,1092,1094] (by exact splitCrowded 1080 [1080] [1083,1086] (by decide +kernel) (by apply splitCrowded 1083 [1083] [1086] <;> decide +kernel)) (by exact splitCrowded 1089 [1089] [1092,1094] (by decide +kernel) (by apply splitCrowded 1092 [1092] [1094] <;> decide +kernel)))))

private def rows20to21 : List Row :=
  [mark 53 1 27,mark 58 1 27,mark 34 2 1,mark 36 2 6,
   mark 38 2 17,mark 21 4 6,mark 19 5 4,pin 225 5 172]
private def layer20to21 : List Row :=
  [mark 39 1 22,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 33,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 59 1 50,
   mark 29 2 28,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 14,mark 35 2 28,mark 37 2 36,mark 39 2 4,
   mark 23 3 14,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 5,mark 19 4 15,
   mark 20 4 6,mark 21 4 6,mark 22 4 9,mark 23 4 11]
private theorem part20to21 : Slice 20 21 19 1050 1094 :=
  slices (h:=1211) rows20to21 layer20to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    20 19 [53] [16,19,20] [1051,1053,1055,1057,1059,1061,1064,1066,1069,1072,1075,1078,1081,1085,1089,1092,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 47 [34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1066 [1051,1053,1055,1057,1059,1061,1064,1066] [1069,1072,1075,1078,1081,1085,1089,1092,1094] (by exact splitCrowded 1057 [1051,1053,1055,1057] [1059,1061,1064,1066] (by apply splitCrowded 1053 [1051,1053] [1055,1057] <;> decide +kernel) (by apply splitCrowded 1061 [1059,1061] [1064,1066] <;> decide +kernel)) (by exact splitCrowded 1078 [1069,1072,1075,1078] [1081,1085,1089,1092,1094] (by apply splitCrowded 1072 [1069,1072] [1075,1078] <;> decide +kernel) (by apply splitCrowded 1085 [1081,1085] [1089,1092,1094] <;> decide +kernel)))

theorem band20 : FiniteCuts19227.Band 20 20 1050 1094 :=
  combine (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.CrowdedWindow

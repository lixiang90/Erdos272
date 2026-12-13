module

public import Erdos272.Certificates.N1050.CrowdedBands

@[expose] public section
namespace JSP233.CrowdedWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22to22 : List Row :=
  [mark 40 1 12,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 45 1 21,mark 46 1 21,mark 47 1 38,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 21,mark 23 4 40,mark 21 5 6,pin 225 5 148]
private def layer22to22 : List Row :=
  [mark 38 1 1,mark 39 1 26,mark 44 1 18,mark 47 1 15,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 59 1 5,mark 29 2 6,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 16,
   mark 23 3 1,mark 24 3 4,mark 29 3 8]
private theorem part22to22 : Slice 22 22 17 1050 1094 :=
  slices (h:=1142) rows22to22 layer22to22 [13,14,15,16,17,19,20,21,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    21 17 [319,586,842,913] [13,17,18,19,21,22] [1050,1052,1054,1056,1057,1059,1061,1063,1065,1067,1069,1071,1074,1077,1080,1083,1086,1089,1092,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [13,14,15,16,17,19,20,21,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 48 [36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1067 [1050,1052,1054,1056,1057,1059,1061,1063,1065,1067] [1069,1071,1074,1077,1080,1083,1086,1089,1092,1094] (by exact splitCrowded 1057 [1050,1052,1054,1056,1057] [1059,1061,1063,1065,1067] (by exact splitCrowded 1052 [1050,1052] [1054,1056,1057] (by apply splitCrowded 1050 [1050] [1052] <;> decide +kernel) (by exact splitCrowded 1054 [1054] [1056,1057] (by decide +kernel) (by apply splitCrowded 1056 [1056] [1057] <;> decide +kernel))) (by exact splitCrowded 1061 [1059,1061] [1063,1065,1067] (by apply splitCrowded 1059 [1059] [1061] <;> decide +kernel) (by exact splitCrowded 1063 [1063] [1065,1067] (by decide +kernel) (by apply splitCrowded 1065 [1065] [1067] <;> decide +kernel)))) (by exact splitCrowded 1080 [1069,1071,1074,1077,1080] [1083,1086,1089,1092,1094] (by exact splitCrowded 1071 [1069,1071] [1074,1077,1080] (by apply splitCrowded 1069 [1069] [1071] <;> decide +kernel) (by exact splitCrowded 1074 [1074] [1077,1080] (by decide +kernel) (by apply splitCrowded 1077 [1077] [1080] <;> decide +kernel))) (by exact splitCrowded 1086 [1083,1086] [1089,1092,1094] (by apply splitCrowded 1083 [1083] [1086] <;> decide +kernel) (by exact splitCrowded 1089 [1089] [1092,1094] (by decide +kernel) (by apply splitCrowded 1092 [1092] [1094] <;> decide +kernel)))))

private def rows22to23 : List Row :=
  [mark 43 1 25,mark 46 1 21,mark 51 1 32,mark 59 1 6,
   mark 37 2 1,mark 38 2 17,mark 39 2 21,mark 27 3 11,
   mark 24 4 4,mark 25 4 16,mark 21 6 4,pin 225 6 106]
private def layer22to23 : List Row :=
  [mark 39 1 5,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 18,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 31 2 20,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 35,mark 27 3 8,mark 28 3 10,mark 29 3 33,
   mark 31 3 11,mark 23 4 17,mark 25 4 5,mark 26 4 11,
   mark 21 5 1,mark 22 5 9,mark 23 5 9]
private theorem part22to23 : Slice 22 23 21 1050 1094 :=
  slices (h:=1101) rows22to23 layer22to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    22 21 [87] [17,21,22] [1053,1056,1060,1064,1068,1072,1077,1081,1086,1091,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 47 [34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1068 [1053,1056,1060,1064,1068] [1072,1077,1081,1086,1091,1094] (by apply splitCrowded 1056 [1053,1056] [1060,1064,1068] <;> decide +kernel) (by apply splitCrowded 1081 [1072,1077,1081] [1086,1091,1094] <;> decide +kernel))

theorem band22 : FiniteCuts19227.Band 22 22 1050 1094 :=
  combine (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.CrowdedWindow

module

public import Erdos272.Certificates.N1050.CrowdedBands

@[expose] public section
namespace JSP233.CrowdedWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19to19 : List Row :=
  [mark 38 1 17,mark 39 1 26,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 49 1 46,mark 50 1 15,mark 51 1 9,mark 55 1 42,
   mark 57 1 35,mark 58 1 27,mark 59 1 59,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 30,mark 20 3 20,mark 21 3 11,mark 22 3 9,
   mark 23 3 25,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 17 4 16,mark 18 4 3,mark 19 4 6,pin 225 4 155,
   pin 225 5 82]
private def layer19to19 : List Row :=
  [mark 37 1 6,mark 40 1 12,mark 41 1 48,mark 48 1 8,
   mark 51 1 23,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 56 1 20]
private theorem part19to19 : Slice 19 19 14 1050 1094 :=
  slices (h:=1285) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    18 14 [434,856,963,993] [13,15,16,17,18,19] [1050,1051,1052,1053,1054,1056,1057,1058,1060,1062,1064,1066,1068,1071,1074,1077,1080,1083,1086,1089,1092,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 46 [32,33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1064 [1050,1051,1052,1053,1054,1056,1057,1058,1060,1062,1064] [1066,1068,1071,1074,1077,1080,1083,1086,1089,1092,1094] (by exact splitCrowded 1054 [1050,1051,1052,1053,1054] [1056,1057,1058,1060,1062,1064] (by exact splitCrowded 1051 [1050,1051] [1052,1053,1054] (by apply splitCrowded 1050 [1050] [1051] <;> decide +kernel) (by exact splitCrowded 1052 [1052] [1053,1054] (by decide +kernel) (by apply splitCrowded 1053 [1053] [1054] <;> decide +kernel))) (by exact splitCrowded 1058 [1056,1057,1058] [1060,1062,1064] (by exact splitCrowded 1056 [1056] [1057,1058] (by decide +kernel) (by apply splitCrowded 1057 [1057] [1058] <;> decide +kernel)) (by exact splitCrowded 1060 [1060] [1062,1064] (by decide +kernel) (by apply splitCrowded 1062 [1062] [1064] <;> decide +kernel)))) (by exact splitCrowded 1077 [1066,1068,1071,1074,1077] [1080,1083,1086,1089,1092,1094] (by exact splitCrowded 1068 [1066,1068] [1071,1074,1077] (by apply splitCrowded 1066 [1066] [1068] <;> decide +kernel) (by exact splitCrowded 1071 [1071] [1074,1077] (by decide +kernel) (by apply splitCrowded 1074 [1074] [1077] <;> decide +kernel))) (by exact splitCrowded 1086 [1080,1083,1086] [1089,1092,1094] (by exact splitCrowded 1080 [1080] [1083,1086] (by decide +kernel) (by apply splitCrowded 1083 [1083] [1086] <;> decide +kernel)) (by exact splitCrowded 1089 [1089] [1092,1094] (by decide +kernel) (by apply splitCrowded 1092 [1092] [1094] <;> decide +kernel)))))

private def rows19to20 : List Row :=
  [mark 46 1 21,mark 55 1 21,mark 39 2 3,mark 29 3 6,
   mark 23 4 4,pin 225 5 197]
private def layer19to20 : List Row :=
  [mark 39 1 11,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 21,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 28,mark 29 2 14,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 12,mark 23 3 15,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 14,mark 18 4 3,mark 19 4 19,
   mark 20 4 6,mark 21 4 11,mark 22 4 9,mark 23 4 6]
private theorem part19to20 : Slice 19 20 18 1050 1094 :=
  slices (h:=1284) rows19to20 layer19to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    19 18 [41] [15,18,19] [1050,1052,1054,1056,1058,1060,1062,1064,1066,1068,1071,1074,1077,1080,1083,1086,1090,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1066 [1050,1052,1054,1056,1058,1060,1062,1064,1066] [1068,1071,1074,1077,1080,1083,1086,1090,1094] (by exact splitCrowded 1056 [1050,1052,1054,1056] [1058,1060,1062,1064,1066] (by apply splitCrowded 1052 [1050,1052] [1054,1056] <;> decide +kernel) (by apply splitCrowded 1060 [1058,1060] [1062,1064,1066] <;> decide +kernel)) (by exact splitCrowded 1077 [1068,1071,1074,1077] [1080,1083,1086,1090,1094] (by apply splitCrowded 1071 [1068,1071] [1074,1077] <;> decide +kernel) (by apply splitCrowded 1083 [1080,1083] [1086,1090,1094] <;> decide +kernel)))

theorem band19 : FiniteCuts19227.Band 19 19 1050 1094 :=
  combine (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.CrowdedWindow

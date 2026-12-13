module

public import Erdos272.Certificates.N1050.CrowdedBands

@[expose] public section
namespace JSP233.CrowdedWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18to18 : List Row :=
  [mark 37 1 15,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 45 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 51 1 32,mark 52 1 22,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 69,mark 61 1 3,mark 25 2 8,mark 26 2 11,
   mark 27 2 19,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 22,mark 18 3 21,mark 19 3 19,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 12,pin 225 4 276,pin 225 5 5]
private def layer18to18 : List Row :=
  [mark 38 1 17,mark 39 1 26,mark 44 1 18,mark 46 1 21,
   mark 50 1 15,mark 53 1 60,mark 59 1 1]
private theorem part18to18 : Slice 18 18 13 1050 1094 :=
  slices (h:=1343) rows18to18 layer18to18 [11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    17 13 [513,895,1007,1019] [13,16,18] [1051,1053,1056,1058,1061,1064,1067,1070,1074,1078,1082,1086,1091,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1067 [1051,1053,1056,1058,1061,1064,1067] [1070,1074,1078,1082,1086,1091,1094] (by exact splitCrowded 1056 [1051,1053,1056] [1058,1061,1064,1067] (by decide +kernel) (by apply splitCrowded 1061 [1058,1061] [1064,1067] <;> decide +kernel)) (by exact splitCrowded 1078 [1070,1074,1078] [1082,1086,1091,1094] (by decide +kernel) (by apply splitCrowded 1086 [1082,1086] [1091,1094] <;> decide +kernel)))

private def rows18to19 : List Row :=
  [mark 38 1 17,mark 46 1 5,mark 54 1 9,mark 35 2 14,
   mark 25 3 3,mark 26 3 5,mark 17 4 6,pin 225 4 256,
   pin 225 5 5]
private def layer18to19 : List Row :=
  [mark 37 1 9,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 16,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 55,mark 26 2 6,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 15,mark 36 2 6,mark 37 2 27,
   mark 18 3 3,mark 19 3 19,mark 20 3 6,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 18]
private theorem part18to19 : Slice 18 19 17 1050 1094 :=
  slices (h:=1305) rows18to19 layer18to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    18 17 [41] [15,17,18] [1051,1054,1056,1059,1062,1065,1068,1072,1076,1080,1084,1089,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 46 [32,33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 1065 [1051,1054,1056,1059,1062,1065] [1068,1072,1076,1080,1084,1089,1094] (by apply splitCrowded 1056 [1051,1054,1056] [1059,1062,1065] <;> decide +kernel) (by exact splitCrowded 1076 [1068,1072,1076] [1080,1084,1089,1094] (by decide +kernel) (by apply splitCrowded 1084 [1080,1084] [1089,1094] <;> decide +kernel)))

theorem band18 : FiniteCuts19227.Band 18 18 1050 1094 :=
  combine (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.CrowdedWindow

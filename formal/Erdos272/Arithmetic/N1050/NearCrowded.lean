module

public import Erdos272.Certificates.N1120.JointBands
public import Erdos272.Certificates.N1160.TwinBands

@[expose] public section
namespace JSP233.CrowdedWindow
open JointWindow (jointBands splitJoint)
open RowWindow (Row)
open Width1360Window (bands splitFees)
open TwinWindow (dualBands splitDual)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25 : List Row :=
  [mark 46 1 21,mark 47 1 53,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 17,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 58,mark 43 2 3,
   mark 28 4 38,mark 29 4 17,mark 25 5 20,mark 26 5 2,
   mark 24 6 4,pin 225 6 104]
private def layer25 : List Row :=
  [mark 43 1 28,mark 44 1 18,mark 45 1 21,mark 48 1 8,
   mark 52 1 6,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 34 2 5,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 12,mark 41 2 48,
   mark 42 2 1,mark 43 2 13,mark 29 3 16,mark 31 3 30,
   mark 32 3 16,mark 33 3 19,mark 34 3 10]
theorem band25 : FiniteCuts19227.Band 25 25 1050 1094 :=
  jointBands (h:=1220) rows25 layer25 [15,16,17,18,19,20,21,22,23,24,25,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    24 18 [416,620,823,975,1016,1023] [14,18,20,21,22,25] [1050,1051,1052,1053,1055,1056,1058,1060,1062,1064,1067,1070,1074,1078,1082,1086,1091,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 38 [15,16,17,18,19,20,21,22,23,24,25,28,29,31,32,33,34,35,36,37] [38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 50 [38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitJoint 1062 [1050,1051,1052,1053,1055,1056,1058,1060,1062] [1064,1067,1070,1074,1078,1082,1086,1091,1094] (by exact splitJoint 1053 [1050,1051,1052,1053] [1055,1056,1058,1060,1062] (by apply splitJoint 1051 [1050,1051] [1052,1053] <;> decide +kernel) (by apply splitJoint 1056 [1055,1056] [1058,1060,1062] <;> decide +kernel)) (by exact splitJoint 1074 [1064,1067,1070,1074] [1078,1082,1086,1091,1094] (by apply splitJoint 1067 [1064,1067] [1070,1074] <;> decide +kernel) (by apply splitJoint 1082 [1078,1082] [1086,1091,1094] <;> decide +kernel)))

private def rows26 : List Row :=
  [mark 46 1 21,mark 48 1 8,mark 49 1 46,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 7,mark 57 1 35,mark 58 1 27,mark 33 2 2,
   mark 34 2 15,mark 40 2 12,mark 41 2 8,mark 31 4 20,
   mark 27 5 27,pin 225 6 69]
private def layer26 : List Row :=
  [mark 41 1 41,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 47 1 53,mark 50 1 15,mark 56 1 13,
   mark 59 1 23,mark 33 2 6,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 28 3 10,
   mark 29 3 33,mark 31 3 10,mark 32 3 16,mark 33 3 12,
   mark 26 4 24]
theorem band26 : FiniteCuts19227.Band 26 26 1050 1094 :=
  dualBands (h:=1080) rows26 layer26 [15,16,17,18,19,20,21,22,23,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    24 11 17 19 159 150 [1056,1064,1072,1080,1089,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 38 [15,16,17,18,19,20,21,22,23,26,27,28,29,31,32,33,34,35,36,37] [38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 49 [38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows27 : List Row :=
  [mark 47 1 30,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 36,mark 34 2 14,mark 35 2 23,mark 36 2 6,
   mark 39 2 26,mark 31 4 1,mark 29 5 25,mark 26 6 4,
   pin 225 6 55]
private def layer27 : List Row :=
  [mark 41 1 11,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 24,mark 35 2 6,
   mark 37 2 36,mark 38 2 17,mark 40 2 12,mark 41 2 37,
   mark 31 3 29,mark 32 3 16,mark 33 3 19,mark 34 3 1,
   mark 28 4 36,mark 29 4 8]
theorem band27 : FiniteCuts19227.Band 27 27 1050 1094 :=
  dualBands (h:=1080) rows27 layer27 [16,17,18,19,20,21,22,23,24,25,26,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    25 12 17 19 287 117 [1058,1068,1078,1090,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 38 [16,17,18,19,20,21,22,23,24,25,26,28,29,31,32,33,34,35,36,37] [38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 49 [38,39,40,41,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows28 : List Row :=
  [mark 43 1 2,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 53,mark 35 2 4,mark 36 2 6,mark 37 2 33,
   mark 38 2 17,mark 41 2 45,mark 28 3 7,mark 35 3 25,
   mark 31 5 18,mark 27 6 10,mark 27 7 1,pin 225 6 39]
private def layer28 : List Row :=
  [mark 41 1 4,mark 42 1 1,mark 43 1 41,mark 34 2 15,
   mark 37 2 3,mark 39 2 26,mark 40 2 12,mark 32 3 36,
   mark 33 3 19,mark 30 4 29,mark 27 5 10]
theorem band28 : FiniteCuts19227.Band 28 28 1050 1094 :=
  dualBands (h:=1080) rows28 layer28 [17,18,19,20,21,22,23,25,26,27,28,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    26 11 16 19 450 82 [1064,1080,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 39 [17,18,19,20,21,22,23,25,26,27,28,30,31,32,33,34,35,36,37,38] [39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows29 : List Row :=
  [mark 49 1 18,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 31,
   mark 37 2 11,mark 38 2 17,mark 40 2 3,mark 43 2 43,
   mark 44 2 18,mark 37 3 12,mark 32 5 16,mark 29 6 14,
   mark 27 7 6,pin 225 6 57]
private def layer29 : List Row :=
  [mark 46 1 13,mark 47 1 53,mark 48 1 8,mark 49 1 28,
   mark 39 2 26,mark 40 2 9,mark 41 2 48,mark 42 2 1,
   mark 45 2 21,mark 46 2 9,mark 33 3 14,mark 34 3 15,
   mark 35 3 28,mark 36 3 6,mark 37 3 14,mark 31 4 56,
   mark 33 4 5,mark 29 5 3]
theorem band29 : FiniteCuts19227.Band 29 29 1050 1094 :=
  dualBands (h:=1300) rows29 layer29 [17,18,19,20,21,22,23,24,25,26,27,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    27 10 15 19 428 118 [1054,1060,1067,1075,1084,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 39 [17,18,19,20,21,22,23,24,25,26,27,29,31,32,33,34,35,36,37,38] [39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 52 [39,40,41,43,44,45,46,47,48,49,50,51] [52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

end JSP233.CrowdedWindow

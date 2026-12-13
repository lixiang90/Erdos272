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

private def rows11 : List Row :=
  [mark 15 1 40,mark 16 1 8,mark 17 1 18,mark 18 1 3,
   mark 19 1 19,mark 20 1 6,mark 21 1 11,mark 22 1 9,
   mark 23 1 25,mark 24 1 4,mark 25 1 20,mark 26 1 11,
   mark 27 1 19,mark 28 1 10,mark 29 1 33,mark 31 1 30,
   mark 32 1 16,mark 33 1 19,mark 34 1 15,mark 35 1 28,
   mark 36 1 6,mark 37 1 36,mark 38 1 17,mark 39 1 26,
   mark 40 1 12,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 14,pin 225 2 879]
theorem band11 : FiniteCuts19227.Band 11 12 1050 1094 :=
  bands (h:=1800) rows11 [] [7,8,9,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    11 9 10 0 901 [1056,1064,1073,1083,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 35 [7,8,9,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def rows13 : List Row :=
  [mark 33 1 15,mark 34 1 15,mark 35 1 28,mark 36 1 6,
   mark 52 1 419,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 8,mark 15 2 26,mark 16 2 8,
   mark 17 2 18,mark 18 2 3,mark 19 2 19,mark 20 2 6,
   mark 21 2 11,mark 22 2 9,mark 23 2 25,mark 24 2 4,
   mark 25 2 20,mark 26 2 11,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 4,
   pin 225 4 523]
theorem band13 : FiniteCuts19227.Band 13 13 1050 1094 :=
  dualBands (h:=1650) rows13 [] [9,10,11,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,52,53,54,55,56,57,58,59,61,62]
    12 9 11 11 0 1138 [1059,1069,1079,1089,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 29 [9,10,11,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,52,53,54,55,56,57,58,59,61,62] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows14 : List Row :=
  [mark 33 1 4,mark 47 1 345,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,mark 64 1 16,mark 15 2 24,mark 16 2 8,
   mark 17 2 18,mark 18 2 3,mark 19 2 19,mark 20 2 6,
   mark 21 2 11,mark 22 2 9,mark 23 2 25,mark 24 2 4,
   mark 25 2 20,mark 26 2 11,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 15,
   pin 225 4 554]
theorem band14 : FiniteCuts19227.Band 14 14 1050 1094 :=
  dualBands (h:=1750) rows14 [] [10,11,12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    13 10 11 12 0 1207 [1056,1064,1072,1080,1089,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [10,11,12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows15 : List Row :=
  [mark 43 1 169,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 60,mark 62 1 29,mark 63 1 33,
   mark 64 1 13,mark 21 2 11,mark 22 2 9,mark 23 2 25,
   mark 24 2 4,mark 25 2 20,mark 26 2 11,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 14,mark 15 3 12,mark 16 3 8,mark 17 3 18,
   mark 18 3 3,mark 19 3 19,mark 20 3 6,pin 225 4 437]
theorem band15 : FiniteCuts19227.Band 15 15 1050 1094 :=
  dualBands (h:=1630) rows15 [] [11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    14 10 12 12 0 919 [1051,1053,1056,1059,1062,1065,1068,1072,1076,1080,1084,1089,1094]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 51 [33,34,35,36,37,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitDual 1065 [1051,1053,1056,1059,1062,1065] [1068,1072,1076,1080,1084,1089,1094] (by decide +kernel) (by apply splitDual 1076 [1068,1072,1076] [1080,1084,1089,1094] <;> decide +kernel))

end JSP233.CrowdedWindow

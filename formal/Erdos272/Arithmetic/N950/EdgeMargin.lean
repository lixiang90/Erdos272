module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17to17 : List Row :=
  [mark 37 1 10,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 47 1 53,mark 48 1 8,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 70,
   mark 61 1 49,mark 24 2 1,mark 25 2 20,mark 26 2 11,
   mark 27 2 19,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 26,mark 15 3 5,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 15 4 2,pin 225 4 313]
private def layer17to17 : List Row :=
  [mark 46 1 21,mark 49 1 46,mark 53 1 60,mark 61 1 11]
private theorem part17to17 : Slice 17 17 12 950 999 :=
  slices (h:=1432) rows17to17 layer17to17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    16 12 [577,954,1074,1078] [13,17] [953,957,962,967,972,978,985,992,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 46 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 967 [953,957,962,967] [972,978,985,992,999] <;> decide +kernel)

private def rows17to18 : List Row :=
  [mark 42 1 1,mark 47 1 20,mark 58 1 27,mark 28 2 10,
   mark 37 2 7,mark 24 3 2,mark 25 3 9,pin 225 4 289,
   pin 225 5 5]
private def layer17to18 : List Row :=
  [mark 37 1 9,mark 38 1 17,mark 39 1 26,mark 40 1 12,
   mark 41 1 48,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 46 1 21,mark 47 1 33,mark 48 1 8,mark 49 1 46,
   mark 50 1 15,mark 51 1 32,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 59 1 70,mark 61 1 43,mark 25 2 12,mark 26 2 11,
   mark 27 2 19,mark 29 2 33,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 20,mark 16 3 8,mark 17 3 18,mark 18 3 3,
   mark 19 3 19,mark 20 3 6,mark 21 3 11,mark 22 3 9,
   mark 23 3 25,mark 24 3 2]
private theorem part17to18 : Slice 17 18 16 950 999 :=
  slices (h:=1396) rows17to18 layer17to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    17 16 [48] [15,17] [952,955,959,963,967,972,977,983,989,995,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 46 [32,33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 967 [952,955,959,963,967] [972,977,983,989,995,999] (by decide +kernel) (by apply splitCrowded 983 [972,977,983] [989,995,999] <;> decide +kernel))

theorem band17 : FiniteCuts19227.Band 17 17 950 999 :=
  combine (by decide) (by decide) (by decide) part17to17 part17to18

end JSP233.MarginWindow

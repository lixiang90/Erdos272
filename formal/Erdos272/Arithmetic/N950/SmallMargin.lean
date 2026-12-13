module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows15to15 : List Row :=
  [mark 41 1 24,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 55 1 42,mark 57 1 35,mark 59 1 70,
   mark 61 1 3,mark 62 1 29,mark 63 1 33,mark 64 1 32,
   mark 65 1 59,mark 68 1 30,mark 69 1 40,mark 25 2 4,
   mark 26 2 11,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 26,mark 40 2 12,mark 41 2 24,mark 13 3 12,
   mark 14 3 5,mark 15 3 7,mark 16 3 8,mark 17 3 18,
   mark 18 3 3,mark 19 3 19,mark 20 3 6,mark 21 3 11,
   mark 22 3 9,mark 23 3 25,mark 24 3 4,mark 25 3 16,
   pin 225 4 432]
private def layer15to15 : List Row :=
  [mark 42 1 1,mark 43 1 43,mark 44 1 18,mark 53 1 60,
   mark 54 1 9,mark 56 1 20,mark 58 1 27,mark 61 1 58,
   mark 66 1 5,mark 67 1 67]
private theorem part15to15 : Slice 15 15 10 950 999 :=
  slices (h:=1846) rows15to15 layer15to15 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69]
    14 10 [614,1230,1384,1387] [15] [953,958,963,969,975,982,990,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] (by decide +kernel) (by apply splitCells 50 [29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68,69] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 969 [953,958,963,969] [975,982,990,999] (by apply splitCrowded 958 [953,958] [963,969] <;> decide +kernel) (by apply splitCrowded 982 [975,982] [990,999] <;> decide +kernel))

private def rows15to16 : List Row :=
  [mark 67 1 44,mark 31 2 10,mark 22 3 9,mark 24 3 4,
   pin 225 4 388,pin 225 5 14]
private def layer15to16 : List Row :=
  [mark 41 1 33,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 70,mark 61 1 60,
   mark 62 1 29,mark 63 1 33,mark 64 1 32,mark 65 1 59,
   mark 66 1 5,mark 67 1 23,mark 68 1 25,mark 27 2 19,
   mark 28 2 10,mark 29 2 33,mark 31 2 21,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 12,
   mark 41 2 16,mark 14 3 5,mark 15 3 7,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 23 3 25,mark 25 3 20,mark 26 3 11]
private theorem part15to16 : Slice 15 16 14 950 999 :=
  slices (h:=1771) rows15to16 layer15to16 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68]
    15 14 [43] [15] [951,953,955,958,960,963,966,970,974,978,983,989,996,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] (by decide +kernel) (by apply splitCells 49 [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65,66,67,68] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 966 [951,953,955,958,960,963,966] [970,974,978,983,989,996,999] (by exact splitCrowded 955 [951,953,955] [958,960,963,966] (by apply splitCrowded 951 [951] [953,955] <;> decide +kernel) (by apply splitCrowded 960 [958,960] [963,966] <;> decide +kernel)) (by exact splitCrowded 978 [970,974,978] [983,989,996,999] (by apply splitCrowded 970 [970] [974,978] <;> decide +kernel) (by apply splitCrowded 989 [983,989] [996,999] <;> decide +kernel)))

theorem band15 : FiniteCuts19227.Band 15 15 950 999 :=
  combine (by decide) (by decide) (by decide) part15to15 part15to16

end JSP233.MarginWindow

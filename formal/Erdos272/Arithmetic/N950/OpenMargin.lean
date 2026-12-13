module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16to16 : List Row :=
  [mark 40 1 12,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 46 1 21,mark 47 1 53,mark 49 1 46,
   mark 51 1 32,mark 53 1 60,mark 54 1 9,mark 58 1 27,
   mark 59 1 70,mark 61 1 37,mark 62 1 29,mark 63 1 33,
   mark 25 2 2,mark 26 2 11,mark 27 2 19,mark 28 2 10,
   mark 29 2 33,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 16,mark 14 3 5,mark 15 3 7,
   mark 16 3 8,mark 17 3 18,mark 18 3 3,mark 19 3 19,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 18,pin 225 4 350,pin 225 5 14]
private def layer16to16 : List Row :=
  [mark 39 1 11,mark 45 1 21,mark 48 1 8,mark 50 1 15,
   mark 52 1 22,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 61 1 23,mark 64 1 32,mark 65 1 41]
private theorem part16to16 : Slice 16 16 11 950 999 :=
  slices (h:=1618) rows16to16 layer16to16 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
    15 11 [538,1078,1213,1224] [14,16] [952,956,960,965,970,976,982,989,996,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] (by decide +kernel) (by apply splitCells 47 [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 970 [952,956,960,965,970] [976,982,989,996,999] (by exact splitCrowded 956 [952,956] [960,965,970] (by decide +kernel) (by apply splitCrowded 960 [960] [965,970] <;> decide +kernel)) (by exact splitCrowded 982 [976,982] [989,996,999] (by decide +kernel) (by apply splitCrowded 989 [989] [996,999] <;> decide +kernel)))

private def rows16to17 : List Row :=
  [mark 46 1 1,mark 57 1 35,mark 29 2 13,mark 15 4 2,
   pin 225 4 342]
private def layer16to17 : List Row :=
  [mark 39 1 25,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 20,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 58 1 27,mark 59 1 70,
   mark 61 1 60,mark 62 1 29,mark 63 1 33,mark 64 1 24,
   mark 25 2 11,mark 26 2 11,mark 27 2 19,mark 28 2 10,
   mark 29 2 20,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 2,mark 15 3 5,mark 16 3 8,
   mark 17 3 18,mark 18 3 3,mark 19 3 19,mark 20 3 6,
   mark 21 3 11,mark 22 3 9,mark 23 3 25,mark 24 3 4,
   mark 25 3 9]
private theorem part16to17 : Slice 16 17 15 950 999 :=
  slices (h:=1547) rows16to17 layer16to17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    16 15 [35] [15,16] [952,955,959,963,967,972,977,982,988,994,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 47 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 967 [952,955,959,963,967] [972,977,982,988,994,999] (by exact splitCrowded 955 [952,955] [959,963,967] (by decide +kernel) (by apply splitCrowded 959 [959] [963,967] <;> decide +kernel)) (by exact splitCrowded 982 [972,977,982] [988,994,999] (by apply splitCrowded 972 [972] [977,982] <;> decide +kernel) (by apply splitCrowded 988 [988] [994,999] <;> decide +kernel)))

theorem band16 : FiniteCuts19227.Band 16 16 950 999 :=
  combine (by decide) (by decide) (by decide) part16to16 part16to17

end JSP233.MarginWindow

module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18to18 : List Row :=
  [mark 40 1 5,mark 43 1 43,mark 44 1 18,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 35,mark 58 1 3,mark 59 1 70,mark 62 1 29,
   mark 63 1 33,mark 29 2 33,mark 31 2 17,mark 32 2 16,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 26,mark 40 2 7,
   mark 20 3 6,mark 21 3 11,mark 22 3 9,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 16 4 8,mark 17 4 18,mark 18 4 3,
   mark 19 4 19,mark 20 4 1,pin 225 4 58,pin 225 5 199]
private def layer18to18 : List Row :=
  [mark 41 1 48,mark 42 1 1,mark 45 1 21,mark 52 1 22,
   mark 53 1 60,mark 58 1 25,mark 61 1 60,mark 31 2 13]
private theorem part18to18 : Slice 18 18 13 950 999 :=
  slices (h:=1438) rows18to18 layer18to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63]
    17 13 [480,944,1077,1138] [12,15,18] [951,953,956,959,962,965,968,972,976,980,985,990,996,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] (by decide +kernel) (by apply splitCells 48 [32,33,34,35,36,37,38,39,40,41,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 968 [951,953,956,959,962,965,968] [972,976,980,985,990,996,999] (by exact splitCrowded 956 [951,953,956] [959,962,965,968] (by decide +kernel) (by apply splitCrowded 962 [959,962] [965,968] <;> decide +kernel)) (by exact splitCrowded 980 [972,976,980] [985,990,996,999] (by decide +kernel) (by apply splitCrowded 990 [985,990] [996,999] <;> decide +kernel)))

private def rows18to19 : List Row :=
  [mark 48 1 1,mark 55 1 42,mark 31 2 6,mark 41 2 8,
   mark 29 3 8,mark 22 4 6,pin 225 5 232]
private def layer18to19 : List Row :=
  [mark 41 1 40,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 7,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 56 1 20,mark 57 1 35,
   mark 58 1 27,mark 59 1 70,mark 61 1 60,mark 62 1 29,
   mark 63 1 33,mark 64 1 2,mark 29 2 15,mark 31 2 25,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 22 3 4,mark 23 3 25,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 11,mark 17 4 18,mark 18 4 3,mark 19 4 19,
   mark 20 4 6,mark 21 4 11]
private theorem part18to19 : Slice 18 19 17 950 999 :=
  slices (h:=1415) rows18to19 layer18to19 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64]
    18 17 [40] [14,17,18] [952,955,959,963,967,972,977,982,988,994,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] (by decide +kernel) (by apply splitCells 48 [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] [48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 967 [952,955,959,963,967] [972,977,982,988,994,999] (by apply splitCrowded 955 [952,955] [959,963,967] <;> decide +kernel) (by apply splitCrowded 982 [972,977,982] [988,994,999] <;> decide +kernel))

theorem band18 : FiniteCuts19227.Band 18 18 950 999 :=
  combine (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.MarginWindow

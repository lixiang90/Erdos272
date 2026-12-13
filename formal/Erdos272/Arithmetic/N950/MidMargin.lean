module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19to19 : List Row :=
  [mark 40 1 6,mark 43 1 43,mark 44 1 5,mark 46 1 21,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 52 1 22,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 58 1 27,
   mark 59 1 70,mark 61 1 60,mark 62 1 22,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 2,mark 35 2 28,
   mark 36 2 6,mark 39 2 26,mark 22 3 4,mark 23 3 25,
   mark 24 3 4,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 14,mark 17 4 18,mark 18 4 3,
   mark 19 4 19,mark 20 4 6,mark 21 4 11,mark 22 4 6,
   pin 225 5 200,pin 225 6 17]
private def layer19to19 : List Row :=
  [mark 41 1 48,mark 42 1 1,mark 44 1 13,mark 45 1 21,
   mark 47 1 53,mark 51 1 32,mark 53 1 60,mark 57 1 35,
   mark 29 2 19,mark 34 2 14,mark 37 2 36,mark 38 2 17,
   mark 40 2 6]
private theorem part19to19 : Slice 19 19 14 950 999 :=
  slices (h:=1358) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62]
    18 14 [414,812,1018,1086] [12,15,16,17,19] [951,953,956,959,962,965,968,972,976,980,984,989,994,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 32 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] (by decide +kernel) (by apply splitCells 47 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61,62] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 968 [951,953,956,959,962,965,968] [972,976,980,984,989,994,999] (by exact splitCrowded 956 [951,953,956] [959,962,965,968] (by apply splitCrowded 951 [951] [953,956] <;> decide +kernel) (by apply splitCrowded 962 [959,962] [965,968] <;> decide +kernel)) (by exact splitCrowded 980 [972,976,980] [984,989,994,999] (by apply splitCrowded 972 [972] [976,980] <;> decide +kernel) (by apply splitCrowded 989 [984,989] [994,999] <;> decide +kernel)))

private def rows19to20 : List Row :=
  [mark 47 1 42,mark 32 2 3,mark 29 3 6,mark 23 4 4,
   pin 225 5 197]
private def layer19to20 : List Row :=
  [mark 39 1 12,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 11,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 35,mark 58 1 27,
   mark 59 1 70,mark 61 1 26,mark 29 2 14,mark 31 2 30,
   mark 32 2 13,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 15,
   mark 23 3 16,mark 24 3 4,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 13,mark 18 4 3,
   mark 19 4 19,mark 20 4 6,mark 21 4 11,mark 22 4 9,
   mark 23 4 6]
private theorem part19to20 : Slice 19 20 18 950 999 :=
  slices (h:=1282) rows19to20 layer19to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]
    19 18 [40] [15,18,19] [952,955,958,961,965,969,973,977,982,987,992,998,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 33 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32] [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61] (by decide +kernel) (by apply splitCells 47 [33,34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 969 [952,955,958,961,965,969] [973,977,982,987,992,998,999] (by apply splitCrowded 958 [952,955,958] [961,965,969] <;> decide +kernel) (by exact splitCrowded 982 [973,977,982] [987,992,998,999] (by decide +kernel) (by apply splitCrowded 992 [987,992] [998,999] <;> decide +kernel)))

theorem band19 : FiniteCuts19227.Band 19 19 950 999 :=
  combine (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.MarginWindow

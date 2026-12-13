module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows25to25 : List Row :=
  [mark 40 1 9,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 44 1 18,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 7,mark 32 2 8,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 26,mark 40 2 3,mark 28 3 2,
   mark 29 3 33,mark 31 3 30,mark 32 3 8,mark 25 4 5,
   mark 26 4 11,mark 27 4 19,mark 28 4 9,mark 25 5 15,
   mark 24 6 4,pin 225 6 67]
private def layer25to25 : List Row :=
  []
private theorem part25to25 : Slice 25 25 20 950 999 :=
  slices (h:=1001) rows25to25 layer25to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    24 20 [499,666,750,800] [16,25] [952,955,958,961,965,969,972,976,980,984,988,992,996,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 972 [952,955,958,961,965,969,972] [976,980,984,988,992,996,999] (by apply splitCrowded 958 [952,955,958] [961,965,969,972] <;> decide +kernel) (by apply splitCrowded 984 [976,980,984] [988,992,996,999] <;> decide +kernel))

private def rows25to26 : List Row :=
  [mark 47 1 44,mark 49 1 46,mark 38 2 3,mark 39 2 19,
   mark 31 3 8,mark 32 3 15,mark 26 4 6,mark 27 4 7,
   mark 27 5 13,pin 225 6 55]
private def layer25to26 : List Row :=
  [mark 39 1 7,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 9,mark 48 1 8,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 18,mark 32 2 2,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 14,mark 29 3 30,mark 31 3 22,mark 25 4 9,
   mark 26 4 5,mark 28 4 10,mark 29 4 3,mark 25 5 12]
private theorem part25to26 : Slice 25 26 24 950 999 :=
  slices (h:=1000) rows25to26 layer25to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    25 24 [94] [25] [959,969,980,990,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band25 : FiniteCuts19227.Band 25 25 950 999 :=
  combine (by decide) (by decide) (by decide) part25to25 part25to26

end JSP233.MarginWindow

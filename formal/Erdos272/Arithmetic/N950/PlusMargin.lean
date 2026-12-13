module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26to26 : List Row :=
  [mark 39 1 7,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 18,mark 32 2 2,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 17,mark 39 2 19,mark 29 3 30,
   mark 31 3 30,mark 32 3 15,mark 25 4 15,mark 26 4 11,
   mark 28 4 10,mark 29 4 3,mark 25 5 5,mark 27 5 19,
   pin 225 6 55]
private def layer26to26 : List Row :=
  []
private theorem part26to26 : Slice 26 26 21 950 999 :=
  slices (h:=1000) rows26to26 layer26to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    25 21 [499,666,750,800] [19,26] [952,955,959,963,967,971,975,980,985,990,995,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 971 [952,955,959,963,967,971] [975,980,985,990,995,999] (by apply splitCrowded 959 [952,955,959] [963,967,971] <;> decide +kernel) (by apply splitCrowded 985 [975,980,985] [990,995,999] <;> decide +kernel))

private def rows26to27 : List Row :=
  [mark 49 1 31,mark 54 1 9,mark 56 1 20,mark 39 2 13,
   mark 40 2 12,mark 41 2 11,mark 33 3 2,mark 29 4 11,
   mark 29 5 5,mark 26 6 4,pin 225 6 42]
private def layer26to27 : List Row :=
  [mark 41 1 37,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 15,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 55 1 42,mark 57 1 32,mark 33 2 12,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 13,mark 29 3 6,mark 31 3 30,
   mark 32 3 16,mark 33 3 5,mark 26 4 7,mark 27 4 1,
   mark 28 4 10,mark 29 4 12,mark 27 5 18]
private theorem part26to27 : Slice 26 27 25 950 999 :=
  slices (h:=1001) rows26to27 layer26to27 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    26 25 [79] [26] [968,988,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 37 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36] [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band26 : FiniteCuts19227.Band 26 26 950 999 :=
  combine (by decide) (by decide) (by decide) part26to26 part26to27

end JSP233.MarginWindow

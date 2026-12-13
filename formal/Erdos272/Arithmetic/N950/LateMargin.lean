module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows23to23 : List Row :=
  [mark 41 1 48,mark 43 1 43,mark 44 1 18,mark 45 1 21,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 52 1 22,
   mark 53 1 48,mark 55 1 42,mark 56 1 20,mark 23 4 20,
   mark 24 4 4,mark 25 4 20,mark 26 4 7,mark 22 5 9,
   mark 23 5 5,pin 225 5 23,pin 225 6 84]
private def layer23to23 : List Row :=
  [mark 39 1 19,mark 40 1 12,mark 42 1 1,mark 46 1 21,
   mark 47 1 53,mark 51 1 32,mark 53 1 13,mark 54 1 9,
   mark 57 1 32,mark 31 2 27,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 8,mark 26 3 5,mark 27 3 19,
   mark 28 3 10,mark 29 3 33,mark 31 3 3]
private theorem part23to23 : Slice 23 23 18 950 999 :=
  slices (h:=1066) rows23to23 layer23to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    22 18 [339,537,728,852] [13,16,19,23] [952,955,958,961,964,968,972,976,980,984,988,992,996,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 46 [34,35,36,37,38,39,40,41,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 972 [952,955,958,961,964,968,972] [976,980,984,988,992,996,999] (by exact splitCrowded 958 [952,955,958] [961,964,968,972] (by apply splitCrowded 952 [952] [955,958] <;> decide +kernel) (by apply splitCrowded 964 [961,964] [968,972] <;> decide +kernel)) (by exact splitCrowded 984 [976,980,984] [988,992,996,999] (by apply splitCrowded 976 [976] [980,984] <;> decide +kernel) (by apply splitCrowded 992 [988,992] [996,999] <;> decide +kernel)))

private def rows23to24 : List Row :=
  [mark 44 1 18,mark 48 1 8,mark 50 1 15,mark 51 1 26,
   mark 37 2 10,mark 38 2 17,mark 29 3 8,mark 31 3 12,
   mark 23 5 13,pin 225 6 80]
private def layer23to24 : List Row :=
  [mark 39 1 26,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 45 1 21,mark 46 1 21,mark 47 1 53,
   mark 49 1 46,mark 51 1 6,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 14,mark 31 2 19,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 26,mark 26 3 4,mark 27 3 19,
   mark 28 3 10,mark 29 3 25,mark 24 4 4,mark 25 4 20,
   mark 26 4 7,mark 23 5 13]
private theorem part23to24 : Slice 23 24 22 950 999 :=
  slices (h:=1001) rows23to24 layer23to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    23 22 [74] [20,23] [954,959,964,969,974,979,984,990,995,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 46 [35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 974 [954,959,964,969,974] [979,984,990,995,999] <;> decide +kernel)

theorem band23 : FiniteCuts19227.Band 23 23 950 999 :=
  combine (by decide) (by decide) (by decide) part23to23 part23to24

end JSP233.MarginWindow

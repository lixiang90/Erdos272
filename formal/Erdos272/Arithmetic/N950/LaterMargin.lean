module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows24to24 : List Row :=
  [mark 41 1 19,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 14,mark 35 2 19,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 8,mark 27 3 9,mark 28 3 10,
   mark 29 3 33,mark 31 3 16,mark 24 4 4,mark 25 4 20,
   mark 26 4 9,mark 23 5 25,mark 24 5 1,pin 225 6 84]
private def layer24to24 : List Row :=
  [mark 39 1 18,mark 40 1 12,mark 41 1 30,mark 31 2 15,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 9,
   mark 26 3 2,mark 27 3 10]
private theorem part24to24 : Slice 24 24 19 950 999 :=
  slices (h:=1025) rows24to24 layer24to24 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    23 19 [450,607,755,819] [13,19,24] [952,956,960,964,968,972,976,981,986,991,996,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 46 [35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 972 [952,956,960,964,968,972] [976,981,986,991,996,999] (by apply splitCrowded 960 [952,956,960] [964,968,972] <;> decide +kernel) (by apply splitCrowded 986 [976,981,986] [991,996,999] <;> decide +kernel))

private def rows24to25 : List Row :=
  [mark 44 1 18,mark 46 1 21,mark 50 1 15,mark 55 1 16,
   mark 38 2 10,mark 39 2 26,mark 40 2 3,mark 31 3 13,
   mark 32 3 8,mark 27 4 9,mark 28 4 9,mark 24 6 4,
   pin 225 6 67]
private def layer24to25 : List Row :=
  [mark 40 1 9,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 45 1 21,mark 47 1 53,mark 48 1 8,mark 49 1 46,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 26,mark 56 1 20,mark 57 1 7,mark 32 2 9,
   mark 33 2 19,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 7,mark 28 3 2,mark 29 3 33,
   mark 31 3 17,mark 25 4 6,mark 26 4 11,mark 27 4 10,
   mark 25 5 15]
private theorem part24to25 : Slice 24 25 23 950 999 :=
  slices (h:=1001) rows24to25 layer24to25 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    24 23 [92] [23,24] [953,958,962,967,972,978,984,990,997,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 36 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 972 [953,958,962,967,972] [978,984,990,997,999] <;> decide +kernel)

theorem band24 : FiniteCuts19227.Band 24 24 950 999 :=
  combine (by decide) (by decide) (by decide) part24to24 part24to25

end JSP233.MarginWindow

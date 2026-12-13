module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows22to22 : List Row :=
  [mark 39 1 26,mark 41 1 48,mark 42 1 1,mark 43 1 43,
   mark 45 1 21,mark 47 1 46,mark 49 1 46,mark 55 1 42,
   mark 57 1 35,mark 25 3 14,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 23,mark 21 4 6,mark 22 4 9,
   mark 23 4 23,mark 21 5 6,pin 225 5 140]
private def layer22to22 : List Row :=
  [mark 38 1 13,mark 40 1 12,mark 44 1 18,mark 46 1 21,
   mark 47 1 8,mark 48 1 8,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 60,mark 54 1 9,mark 56 1 20,
   mark 29 2 11,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 4,mark 23 3 3,mark 24 3 4,mark 25 3 6]
private theorem part22to22 : Slice 22 22 17 950 999 :=
  slices (h:=1102) rows22to22 layer22to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    21 17 [310,567,812,881] [13,17,18,19,21,22] [951,953,955,957,960,962,964,966,969,972,975,978,981,984,988,992,996,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 46 [34,35,36,37,38,39,40,41,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 969 [951,953,955,957,960,962,964,966,969] [972,975,978,981,984,988,992,996,999] (by exact splitCrowded 957 [951,953,955,957] [960,962,964,966,969] (by exact splitCrowded 953 [951,953] [955,957] (by apply splitCrowded 951 [951] [953] <;> decide +kernel) (by apply splitCrowded 955 [955] [957] <;> decide +kernel)) (by exact splitCrowded 962 [960,962] [964,966,969] (by apply splitCrowded 960 [960] [962] <;> decide +kernel) (by exact splitCrowded 964 [964] [966,969] (by decide +kernel) (by apply splitCrowded 966 [966] [969] <;> decide +kernel)))) (by exact splitCrowded 981 [972,975,978,981] [984,988,992,996,999] (by exact splitCrowded 975 [972,975] [978,981] (by apply splitCrowded 972 [972] [975] <;> decide +kernel) (by apply splitCrowded 978 [978] [981] <;> decide +kernel)) (by exact splitCrowded 988 [984,988] [992,996,999] (by apply splitCrowded 984 [984] [988] <;> decide +kernel) (by exact splitCrowded 992 [992] [996,999] (by decide +kernel) (by apply splitCrowded 996 [996] [999] <;> decide +kernel)))))

private def rows22to23 : List Row :=
  [mark 43 1 11,mark 46 1 21,mark 50 1 15,mark 51 1 32,
   mark 37 2 8,mark 38 2 17,mark 39 2 14,mark 29 3 1,
   mark 31 3 10,mark 25 4 7,mark 26 4 11,mark 27 4 2,
   mark 22 6 4,pin 225 6 99]
private def layer22to23 : List Row :=
  [mark 39 1 13,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 32,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 55 1 42,mark 56 1 20,mark 57 1 35,
   mark 58 1 1,mark 31 2 20,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 28,
   mark 27 3 17,mark 28 3 10,mark 29 3 32,mark 23 4 13,
   mark 24 4 4,mark 25 4 14,mark 22 5 6,mark 23 5 12]
private theorem part22to23 : Slice 22 23 21 950 999 :=
  slices (h:=1062) rows22to23 layer22to23 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    22 21 [87] [18,22] [952,955,958,961,964,967,970,973,976,980,984,988,992,996,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide +kernel) (by apply splitCells 46 [34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 970 [952,955,958,961,964,967,970] [973,976,980,984,988,992,996,999] (by apply splitCrowded 958 [952,955,958] [961,964,967,970] <;> decide +kernel) (by apply splitCrowded 984 [973,976,980,984] [988,992,996,999] <;> decide +kernel))

theorem band22 : FiniteCuts19227.Band 22 22 950 999 :=
  combine (by decide) (by decide) (by decide) part22to22 part22to23

end JSP233.MarginWindow

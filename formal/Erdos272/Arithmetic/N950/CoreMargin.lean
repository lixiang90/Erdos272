module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21to21 : List Row :=
  [mark 39 1 22,mark 40 1 12,mark 41 1 48,mark 43 1 43,
   mark 46 1 21,mark 48 1 8,mark 51 1 32,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 7,mark 34 2 15,
   mark 38 2 3,mark 24 3 2,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 16,mark 20 4 3,
   mark 21 4 11,mark 22 4 9,mark 23 4 25,mark 24 4 2,
   mark 20 5 4,pin 225 5 159]
private def layer21to21 : List Row :=
  [mark 42 1 1,mark 44 1 18,mark 45 1 21,mark 47 1 53,
   mark 49 1 46,mark 50 1 15,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 58 1 20,mark 29 2 18,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 14,mark 39 2 4]
private theorem part21to21 : Slice 21 21 16 950 999 :=
  slices (h:=1147) rows21to21 layer21to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    20 16 [306,592,859,917] [13,16,17,18,19,20,21] [951,952,954,956,958,960,962,964,966,968,971,974,977,980,984,988,992,996,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide +kernel) (by apply splitCells 47 [34,35,36,37,38,39,40,41,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 966 [951,952,954,956,958,960,962,964,966] [968,971,974,977,980,984,988,992,996,999] (by exact splitCrowded 956 [951,952,954,956] [958,960,962,964,966] (by exact splitCrowded 952 [951,952] [954,956] (by apply splitCrowded 951 [951] [952] <;> decide +kernel) (by apply splitCrowded 954 [954] [956] <;> decide +kernel)) (by exact splitCrowded 960 [958,960] [962,964,966] (by apply splitCrowded 958 [958] [960] <;> decide +kernel) (by exact splitCrowded 962 [962] [964,966] (by decide +kernel) (by apply splitCrowded 964 [964] [966] <;> decide +kernel)))) (by exact splitCrowded 980 [968,971,974,977,980] [984,988,992,996,999] (by exact splitCrowded 971 [968,971] [974,977,980] (by apply splitCrowded 968 [968] [971] <;> decide +kernel) (by exact splitCrowded 974 [974] [977,980] (by decide +kernel) (by apply splitCrowded 977 [977] [980] <;> decide +kernel))) (by exact splitCrowded 988 [984,988] [992,996,999] (by apply splitCrowded 984 [984] [988] <;> decide +kernel) (by exact splitCrowded 992 [992] [996,999] (by decide +kernel) (by apply splitCrowded 996 [996] [999] <;> decide +kernel)))))

private def rows21to22 : List Row :=
  [mark 43 1 43,mark 57 1 23,mark 37 2 17,mark 29 3 21,
   mark 21 5 7,mark 21 6 3,pin 225 5 135,pin 225 6 2]
private def layer21to22 : List Row :=
  [mark 38 1 8,mark 39 1 26,mark 40 1 12,mark 41 1 48,
   mark 42 1 1,mark 44 1 18,mark 45 1 21,mark 46 1 21,
   mark 47 1 53,mark 48 1 8,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 53 1 60,mark 54 1 9,
   mark 55 1 42,mark 56 1 20,mark 57 1 12,mark 58 1 8,
   mark 29 2 6,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 36 2 6,mark 37 2 19,
   mark 38 2 10,mark 24 3 3,mark 25 3 20,mark 26 3 11,
   mark 27 3 19,mark 28 3 10,mark 29 3 6,mark 21 4 2,
   mark 22 4 9,mark 23 4 25,mark 24 4 2]
private theorem part21to22 : Slice 21 22 20 950 999 :=
  slices (h:=1107) rows21to22 layer21to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    21 20 [72] [16,20,21] [952,955,959,963,967,971,975,980,985,990,995,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide +kernel) (by apply splitCells 46 [34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 971 [952,955,959,963,967,971] [975,980,985,990,995,999] (by apply splitCrowded 959 [952,955,959] [963,967,971] <;> decide +kernel) (by apply splitCrowded 985 [975,980,985] [990,995,999] <;> decide +kernel))

theorem band21 : FiniteCuts19227.Band 21 21 950 999 :=
  combine (by decide) (by decide) (by decide) part21to21 part21to22

end JSP233.MarginWindow

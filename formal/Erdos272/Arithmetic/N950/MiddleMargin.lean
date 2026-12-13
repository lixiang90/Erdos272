module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20to20 : List Row :=
  [mark 39 1 22,mark 40 1 12,mark 41 1 46,mark 43 1 43,
   mark 45 1 21,mark 47 1 53,mark 49 1 46,mark 50 1 15,
   mark 51 1 32,mark 52 1 22,mark 55 1 42,mark 32 2 16,
   mark 33 2 19,mark 37 2 28,mark 23 3 16,mark 24 3 4,
   mark 25 3 20,mark 26 3 11,mark 27 3 19,mark 28 3 10,
   mark 29 3 16,mark 19 4 19,mark 20 4 6,mark 21 4 11,
   mark 22 4 9,mark 23 4 10,mark 18 5 1,pin 225 5 188]
private def layer20to20 : List Row :=
  [mark 41 1 3,mark 42 1 1,mark 44 1 18,mark 46 1 21,
   mark 48 1 8,mark 53 1 60,mark 54 1 9,mark 56 1 20,
   mark 57 1 35,mark 58 1 27,mark 59 1 61,mark 29 2 17,
   mark 31 2 30,mark 34 2 15,mark 35 2 28,mark 36 2 6,
   mark 37 2 8,mark 38 2 17,mark 39 2 5]
private theorem part20to20 : Slice 20 20 15 950 999 :=
  slices (h:=1238) rows20to20 layer20to20 [12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    19 15 [353,697,927,989] [13,16,17,18,19,20] [950,952,954,956,958,960,962,964,966,969,972,975,978,981,985,989,993,997,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 34 [12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 47 [34,35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 966 [950,952,954,956,958,960,962,964,966] [969,972,975,978,981,985,989,993,997,999] (by exact splitCrowded 956 [950,952,954,956] [958,960,962,964,966] (by exact splitCrowded 952 [950,952] [954,956] (by apply splitCrowded 950 [950] [952] <;> decide +kernel) (by apply splitCrowded 954 [954] [956] <;> decide +kernel)) (by exact splitCrowded 960 [958,960] [962,964,966] (by apply splitCrowded 958 [958] [960] <;> decide +kernel) (by exact splitCrowded 962 [962] [964,966] (by decide +kernel) (by apply splitCrowded 964 [964] [966] <;> decide +kernel)))) (by exact splitCrowded 981 [969,972,975,978,981] [985,989,993,997,999] (by exact splitCrowded 972 [969,972] [975,978,981] (by apply splitCrowded 969 [969] [972] <;> decide +kernel) (by exact splitCrowded 975 [975] [978,981] (by decide +kernel) (by apply splitCrowded 978 [978] [981] <;> decide +kernel))) (by exact splitCrowded 989 [985,989] [993,997,999] (by apply splitCrowded 985 [985] [989] <;> decide +kernel) (by exact splitCrowded 993 [993] [997,999] (by decide +kernel) (by apply splitCrowded 997 [997] [999] <;> decide +kernel)))))

private def rows20to21 : List Row :=
  [mark 45 1 21,mark 53 1 14,mark 36 2 6,mark 37 2 5,
   mark 39 2 13,mark 23 4 2,mark 24 4 4,mark 20 5 4,
   pin 225 5 166]
private def layer20to21 : List Row :=
  [mark 39 1 13,mark 40 1 12,mark 41 1 48,mark 42 1 1,
   mark 43 1 43,mark 44 1 18,mark 46 1 21,mark 47 1 53,
   mark 48 1 8,mark 49 1 46,mark 50 1 15,mark 51 1 32,
   mark 52 1 22,mark 53 1 46,mark 54 1 9,mark 55 1 42,
   mark 56 1 20,mark 57 1 35,mark 58 1 27,mark 59 1 24,
   mark 29 2 14,mark 31 2 30,mark 32 2 16,mark 33 2 19,
   mark 34 2 15,mark 35 2 28,mark 37 2 31,mark 38 2 17,
   mark 24 3 1,mark 25 3 20,mark 26 3 11,mark 27 3 19,
   mark 28 3 10,mark 29 3 20,mark 20 4 3,mark 21 4 11,
   mark 22 4 9,mark 23 4 23]
private theorem part20to21 : Slice 20 21 19 950 999 :=
  slices (h:=1179) rows20to21 layer20to21 [13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
    20 19 [51] [16,19,20] [951,953,956,959,962,965,968,972,976,980,984,988,992,996,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 35 [13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34] [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] (by decide +kernel) (by apply splitCells 47 [35,36,37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 968 [951,953,956,959,962,965,968] [972,976,980,984,988,992,996,999] (by exact splitCrowded 956 [951,953,956] [959,962,965,968] (by decide +kernel) (by apply splitCrowded 962 [959,962] [965,968] <;> decide +kernel)) (by exact splitCrowded 984 [972,976,980,984] [988,992,996,999] (by apply splitCrowded 976 [972,976] [980,984] <;> decide +kernel) (by apply splitCrowded 992 [988,992] [996,999] <;> decide +kernel)))

theorem band20 : FiniteCuts19227.Band 20 20 950 999 :=
  combine (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.MarginWindow

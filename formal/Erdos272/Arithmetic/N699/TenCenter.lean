module

public import Erdos272.Certificates.N712.GapCoreBands
public import Erdos272.Counting.N710.ShortTariff

@[expose] public section
namespace JSP233.CenterWindow
open GapCoreWindow (Slice slices combine)
open RowWindow (Row)
open RowWindow.Row
open GapCorePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows10to10 : List Row :=
  [mark 9 2 8,mark 10 2 4,mark 11 2 10,mark 12 2 6,
   mark 13 2 7,mark 14 2 7,mark 15 2 14,mark 16 2 6,
   mark 17 2 16,mark 18 2 8,mark 19 2 11,mark 20 1 1,
   mark 20 2 8,mark 21 1 20,mark 22 1 8,mark 23 1 18,
   mark 24 1 12,mark 25 1 16,mark 26 1 12,mark 27 1 26,
   mark 28 1 8,mark 29 1 28,mark 30 1 16,mark 31 1 18,
   mark 32 1 16,mark 33 1 22,mark 50 1 430,mark 51 1 50,
   mark 52 1 18,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 56 1 28,mark 57 1 56,mark 58 1 16,mark 59 1 58,
   mark 60 1 23,pin 225 5 889]
private def layer10to10 : List Row :=
  []
private theorem part10to10 : Slice ShortPanel.latest 10 10 5 699 703 :=
  slices ShortPanel.latest (h:=2021) (ρ:=9) rows10to10 layer10to10 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,50,51,52,53,54,55,56,57,58,59,60]
    10 5 [1009,1118,1122,1126] [10] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 26 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] [26,27,28,29,30,31,32,33,50,51,52,53,54,55,56,57,58,59,60] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply GapCoreWindow.splitCrowded 700 [699,700] [701,702,703] <;> decide +kernel)

private def rows10to11 : List Row :=
  [mark 10 2 4,mark 11 2 10,mark 12 2 6,mark 13 2 7,
   mark 14 2 7,mark 15 2 14,mark 16 2 6,mark 17 2 16,
   mark 18 2 8,mark 19 2 11,mark 20 2 9,mark 21 2 13,
   mark 22 2 9,mark 23 2 24,mark 24 2 5,mark 25 2 20,
   mark 26 2 11,mark 27 2 15,mark 44 1 294,mark 45 1 44,
   mark 46 1 16,mark 47 1 25,pin 225 5 795]
private def layer10to11 : List Row :=
  [mark 24 1 2,mark 26 1 1,mark 27 1 12,mark 28 1 8,
   mark 29 1 28,mark 30 1 16,mark 31 1 18,mark 50 1 89,
   mark 51 1 50,mark 52 1 18,mark 53 1 38,mark 54 1 24,
   mark 55 1 34,mark 56 1 28,mark 57 1 56,mark 58 1 16,
   mark 59 1 58,mark 60 1 30,mark 61 1 34,mark 62 1 32,
   mark 63 1 20]
private theorem part10to11 : Slice ShortPanel.latest 10 11 9 699 703 :=
  slices ShortPanel.latest (h:=2021) (ρ:=10) rows10to11 layer10to11 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,44,45,46,47,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
    10 9 [397] [10] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 28 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] [28,29,30,31,44,45,46,47,50,51,52,53,54,55,56,57,58,59,60,61,62,63] (by decide +kernel) (by apply splitCells 53 [28,29,30,31,44,45,46,47,50,51,52] [53,54,55,56,57,58,59,60,61,62,63] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply GapCoreWindow.splitCrowded 700 [699,700] [701,702,703] <;> decide +kernel)

theorem band10 : FiniteCuts19227.Band 10 10 699 703 :=
  combine ShortPanel.latest (by decide) (by decide) (by decide) part10to10 part10to11

end JSP233.CenterWindow

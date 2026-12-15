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

private def rows9to9 : List Row :=
  [mark 8 1 1,mark 8 2 3,mark 9 1 8,mark 10 1 4,
   mark 11 1 10,mark 12 1 6,mark 13 1 7,mark 14 1 7,
   mark 15 1 14,mark 16 1 6,mark 17 1 16,mark 18 1 8,
   mark 19 1 11,mark 20 1 9,mark 21 1 20,mark 22 1 8,
   mark 23 1 18,mark 24 1 12,mark 25 1 16,mark 26 1 12,
   mark 27 1 26,mark 28 1 8,mark 29 1 28,mark 30 1 16,
   mark 31 1 18,mark 32 1 16,mark 33 1 22,mark 34 1 12,
   mark 35 1 34,mark 36 1 18,mark 37 1 22,mark 38 1 16,
   mark 39 1 38,mark 59 1 536,pin 225 5 997]
private def layer9to9 : List Row :=
  []
private theorem part9to9 : Slice ShortPanel.latest 9 9 5 699 703 :=
  slices ShortPanel.latest (h:=2021) (ρ:=0) rows9to9 layer9to9 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,59]
    9 5 [1007,1014,1018] [9] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 23 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,59] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply GapCoreWindow.splitCrowded 700 [699,700] [701,702,703] <;> decide +kernel)

private def rows9to10 : List Row :=
  [mark 9 2 8,mark 10 2 4,mark 11 2 10,mark 12 2 6,
   mark 13 2 7,mark 14 2 7,mark 15 2 14,mark 16 2 6,
   mark 17 2 16,mark 18 2 8,mark 19 2 11,mark 20 1 7,
   mark 20 2 2,mark 21 1 20,mark 22 1 8,mark 23 1 18,
   mark 24 1 12,mark 25 1 16,mark 26 1 12,mark 27 1 26,
   mark 28 1 8,mark 29 1 28,mark 30 1 16,mark 31 1 18,
   mark 32 1 16,mark 33 1 22,mark 50 1 430,mark 51 1 50,
   mark 52 1 18,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 56 1 28,mark 57 1 56,mark 58 1 16,mark 59 1 58,
   mark 60 1 26,pin 225 5 895]
private def layer9to10 : List Row :=
  []
private theorem part9to10 : Slice ShortPanel.latest 9 10 8 699 703 :=
  slices ShortPanel.latest (h:=2021) (ρ:=0) rows9to10 layer9to10 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,50,51,52,53,54,55,56,57,58,59,60]
    10 8 [1009] [9] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 26 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] [26,27,28,29,30,31,32,33,50,51,52,53,54,55,56,57,58,59,60] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply GapCoreWindow.splitCrowded 700 [699,700] [701,702,703] <;> decide +kernel)

theorem band9 : FiniteCuts19227.Band 9 9 699 703 :=
  combine ShortPanel.latest (by decide) (by decide) (by decide) part9to9 part9to10

end JSP233.CenterWindow

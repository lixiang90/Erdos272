module

public import Erdos272.Certificates.N712.GapCoreBands
public import Erdos272.Counting.N710.ShortTariff
public import Erdos272.Certificates.N699.CenterBands

@[expose] public section
namespace JSP233.CenterWindow
open GapCoreWindow (Slice slices combine)
open RowWindow (Row)
open RowWindow.Row
open GapCorePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17to17 : List Row :=
  [mark 16 4 5,mark 17 4 16,mark 18 4 8,mark 19 4 11,
   mark 20 3 2,mark 20 4 7,mark 21 3 17,mark 22 3 9,
   mark 23 3 20,mark 24 3 9,mark 25 3 19,mark 26 3 12,
   mark 27 2 6,mark 27 3 13,mark 28 2 10,mark 29 2 27,
   mark 32 2 16,mark 38 1 8,mark 39 1 38,mark 41 1 40,
   mark 43 1 21,mark 46 1 16,mark 47 1 40,mark 53 1 38,
   mark 55 1 34,mark 56 1 28,mark 57 1 56,pin 225 5 221]
private def layer17to17 : List Row :=
  [mark 29 2 6,mark 30 1 3,mark 31 2 30,mark 33 2 19,
   mark 34 2 15,mark 35 1 4,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 2 9,mark 40 1 12,mark 42 1 20,
   mark 43 1 2,mark 44 1 22,mark 45 1 44,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 18,
   mark 54 1 24,mark 58 1 3]
private theorem part17to17 : Slice ShortPanel.latest 17 17 12 699 703 :=
  CenterBands.slices (h:=1284) (ρ:=34) rows17to17 layer17to17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    16 12 [367,709,966,1019] [9,12,13,14,15,16,17] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide +kernel) (by apply splitCells 44 [30,31,32,33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows17to18 : List Row :=
  [mark 20 4 5,mark 21 4 1,mark 23 1 1,mark 26 3 11,
   mark 30 1 4,mark 35 2 15,pin 225 5 186]
private def layer17to18 : List Row :=
  [mark 17 4 15,mark 18 4 8,mark 19 4 11,mark 20 4 5,
   mark 21 3 10,mark 22 3 9,mark 23 3 25,mark 24 1 4,
   mark 24 3 4,mark 25 3 20,mark 26 1 1,mark 27 2 7,
   mark 27 3 12,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 1 6,
   mark 35 2 13,mark 36 1 12,mark 36 2 6,mark 37 1 3,
   mark 37 2 19,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 18,
   mark 53 1 38,mark 54 1 24,mark 55 1 26]
private theorem part17to18 : Slice ShortPanel.latest 17 18 16 699 703 :=
  slices ShortPanel.latest (h:=1163) (ρ:=43) rows17to18 layer17to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]
    17 16 [55] [12,15,16,17] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] (by decide +kernel) (by apply splitCells 43 [31,32,33,34,35,36,37,38,39,40,41,42] [43,44,45,46,47,48,49,50,51,52,53,54,55] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band17 : FiniteCuts19227.Band 17 17 699 703 :=
  combine ShortPanel.latest (by decide) (by decide) (by decide) part17to17 part17to18

end JSP233.CenterWindow

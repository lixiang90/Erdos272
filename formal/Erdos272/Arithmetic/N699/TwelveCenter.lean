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

private def rows12to12 : List Row :=
  [mark 10 3 5,mark 11 2 10,mark 12 2 6,mark 13 2 7,
   mark 14 2 7,mark 15 2 14,mark 16 2 6,mark 17 2 16,
   mark 18 2 8,mark 19 2 11,mark 20 2 9,mark 21 2 6,
   mark 22 2 9,mark 23 2 25,mark 24 2 4,mark 25 2 20,
   mark 26 2 11,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 20,mark 39 1 114,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 46 1 16,
   mark 47 1 40,mark 48 1 20,mark 49 1 30,mark 51 1 50,
   mark 52 1 18,mark 53 1 7,mark 55 1 34,mark 57 1 56,
   mark 58 1 16,mark 59 1 58,mark 62 1 32,mark 64 1 20,
   mark 66 1 32,mark 67 1 15,pin 225 5 648]
private def layer12to12 : List Row :=
  [mark 21 1 5,mark 24 1 4,mark 45 1 44,mark 50 1 24,
   mark 53 1 31,mark 54 1 24,mark 56 1 28,mark 60 1 30,
   mark 61 1 34,mark 63 1 46,mark 65 1 64]
private theorem part12to12 : Slice ShortPanel.latest 12 12 7 699 703 :=
  slices ShortPanel.latest (h:=2021) (ρ:=0) rows12to12 layer12to12 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67]
    11 7 [673,1346,1355,1359] [12] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 28 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] [28,29,31,32,33,34,35,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 50 [28,29,31,32,33,34,35,39,40,41,42,43,44,45,46,47,48,49] [50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply GapCoreWindow.splitCrowded 700 [699,700] [701,702,703] <;> decide +kernel)

private def rows12to13 : List Row :=
  [mark 11 3 1,mark 12 3 6,mark 13 3 7,mark 14 3 7,
   mark 15 3 14,mark 16 2 6,mark 17 2 16,mark 25 2 3,
   mark 31 2 30,mark 35 1 13,mark 36 1 12,mark 38 1 16,
   mark 61 1 34,mark 65 1 30,mark 68 1 9,pin 225 5 612]
private def layer12to13 : List Row :=
  [mark 18 2 8,mark 19 2 11,mark 20 2 9,mark 21 2 12,
   mark 22 2 9,mark 23 2 25,mark 24 2 4,mark 25 2 18,
   mark 26 2 11,mark 27 2 19,mark 28 2 10,mark 29 2 33,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 22,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 18,
   mark 53 1 38,mark 54 1 24,mark 55 1 34,mark 56 1 28,
   mark 57 1 56,mark 58 1 16,mark 59 1 58,mark 60 1 30,
   mark 62 1 32,mark 63 1 46,mark 64 1 20,mark 65 1 35,
   mark 66 1 32,mark 67 1 42]
private theorem part12to13 : Slice ShortPanel.latest 12 13 11 699 703 :=
  slices ShortPanel.latest (h:=2021) (ρ:=0) rows12to13 layer12to13 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68]
    12 11 [123] [11,12] [699,700,701,702,703]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68] (by decide +kernel) (by apply splitCells 49 [29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply GapCoreWindow.splitCrowded 700 [699,700] [701,702,703] <;> decide +kernel)

theorem band12 : FiniteCuts19227.Band 12 12 699 703 :=
  combine ShortPanel.latest (by decide) (by decide) (by decide) part12to12 part12to13

end JSP233.CenterWindow

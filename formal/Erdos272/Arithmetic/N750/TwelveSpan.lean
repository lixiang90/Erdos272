module

public import Erdos272.Certificates.N750.SpanBands

@[expose] public section
namespace JSP233.SpanWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows12to12 : List Row :=
  [mark 11 2 4,mark 11 3 6,mark 12 2 6,mark 13 2 6,
   mark 14 2 8,mark 15 2 10,mark 16 2 8,mark 17 2 18,
   mark 18 2 3,mark 19 2 15,mark 20 2 10,mark 21 1 1,
   mark 21 2 11,mark 22 2 9,mark 23 2 25,mark 24 1 4,
   mark 24 2 4,mark 25 2 20,mark 26 1 1,mark 26 2 11,
   mark 27 2 19,mark 28 2 10,mark 29 2 33,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 21,
   mark 41 1 163,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 18,
   mark 53 1 38,mark 54 1 24,mark 55 1 34,mark 56 1 28,
   mark 57 1 56,mark 58 1 16,mark 59 1 58,mark 60 1 30,
   mark 61 1 34,mark 62 1 32,mark 63 1 46,mark 64 1 20,
   mark 65 1 64,mark 66 1 32,mark 67 1 16,pin 225 5 647]
private def layer12to12 : List Row :=
  []
private theorem part12to12 : Slice ChainPanel.latest 12 12 7 750 763 :=
  slices ChainPanel.latest (h:=2021) (ρ:=0) rows12to12 layer12to12 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67]
    11 7 [1007,1346,1356,1360] [12] [754,760,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 28 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] [28,29,31,32,33,34,35,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 51 [28,29,31,32,33,34,35,41,42,43,44,45,46,47,48,49,50] [51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by apply splitCrowded 754 [754] [760,763] <;> decide +kernel)

private def rows12to13 : List Row :=
  [mark 12 3 6,mark 13 3 6,mark 14 3 5,mark 17 2 16,
   mark 29 2 16,mark 37 1 38,mark 38 1 16,mark 39 1 4,
   pin 225 5 630]
private def layer12to13 : List Row :=
  [mark 14 2 2,mark 15 2 14,mark 16 2 6,mark 18 2 8,
   mark 19 2 10,mark 20 2 10,mark 21 2 18,mark 22 2 9,
   mark 23 2 19,mark 24 2 10,mark 25 2 18,mark 26 2 12,
   mark 27 2 20,mark 28 2 10,mark 29 2 17,mark 30 2 1,
   mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 37 2 4,mark 41 1 87,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 20,mark 49 1 30,
   mark 50 1 24,mark 51 1 50,mark 52 1 18,mark 53 1 38,
   mark 54 1 24,mark 55 1 34,mark 56 1 28,mark 57 1 56,
   mark 58 1 16,mark 59 1 58,mark 60 1 30,mark 61 1 34,
   mark 62 1 32,mark 63 1 46,mark 64 1 20,mark 65 1 64,
   mark 66 1 32,mark 67 1 33]
private theorem part12to13 : Slice ChainPanel.latest 12 13 11 750 763 :=
  slices ChainPanel.latest (h:=2021) (ρ:=0) rows12to13 layer12to13 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67]
    12 11 [69] [12] [751,754,756,759,762,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 29 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] [29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67] (by decide +kernel) (by apply splitCells 49 [29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,47,48] [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 756 [751,754,756] [759,762,763] (by apply splitCrowded 751 [751] [754,756] <;> decide +kernel) (by apply splitCrowded 759 [759] [762,763] <;> decide +kernel))

theorem band12 : FiniteCuts19227.Band 12 12 750 763 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part12to12 part12to13

end JSP233.SpanWindow

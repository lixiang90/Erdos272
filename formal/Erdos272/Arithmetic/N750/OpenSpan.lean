module

public import Erdos272.Certificates.N750.SpanBands

@[expose] public section
namespace JSP233.SpanWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows16to16 : List Row :=
  [mark 15 4 12,mark 16 4 8,mark 17 3 2,mark 17 4 14,
   mark 18 3 5,mark 19 3 13,mark 20 3 10,mark 21 3 13,
   mark 22 3 9,mark 23 3 24,mark 24 3 5,mark 25 3 20,
   mark 26 3 11,mark 27 2 9,mark 27 3 9,mark 28 1 3,
   mark 28 2 10,mark 29 2 33,mark 30 1 4,mark 31 2 30,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 1 3,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 2 14,mark 40 1 9,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 47 1 40,mark 50 1 24,
   mark 51 1 50,mark 52 1 18,mark 54 1 24,mark 56 1 28,
   mark 57 1 56,mark 59 1 58,mark 60 1 30,pin 225 5 294]
private def layer16to16 : List Row :=
  [mark 39 1 25,mark 40 1 4,mark 41 1 40,mark 46 1 16,
   mark 48 1 20,mark 49 1 30,mark 53 1 38,mark 55 1 34,
   mark 58 1 16,mark 61 1 17]
private theorem part16to16 : Slice ChainPanel.latest 16 16 11 750 763 :=
  slices ChainPanel.latest (h:=1474) (ρ:=33) rows16to16 layer16to16 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]
    15 11 [496,975,1102,1146] [10,12,13,14,15,16] [751,754,756,759,762,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61] (by decide +kernel) (by apply splitCells 46 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 756 [751,754,756] [759,762,763] (by apply splitCrowded 751 [751] [754,756] <;> decide +kernel) (by apply splitCrowded 759 [759] [762,763] <;> decide +kernel))

private def rows16to17 : List Row :=
  [mark 16 4 8,mark 17 4 16,mark 18 4 8,mark 19 4 10,
   mark 20 4 10,mark 21 4 11,mark 23 3 18,mark 24 3 12,
   mark 25 3 16,mark 27 3 22,mark 28 2 1,mark 28 3 7,
   mark 32 2 16,mark 34 2 15,mark 35 2 28,mark 37 2 36,
   mark 38 2 2,mark 39 2 26,mark 43 1 22,mark 46 1 16,
   mark 48 1 20,mark 51 1 48,mark 55 1 34,mark 57 1 56,
   mark 58 1 16,pin 225 5 244]
private def layer16to17 : List Row :=
  [mark 21 3 9,mark 22 3 8,mark 26 3 12,mark 28 3 1,
   mark 29 2 30,mark 30 1 1,mark 30 2 3,mark 31 2 30,
   mark 33 2 19,mark 35 1 3,mark 36 2 6,mark 38 2 16,
   mark 39 1 12,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 44 1 22,mark 45 1 44,mark 47 1 40,mark 49 1 30,
   mark 50 1 24,mark 51 1 2,mark 52 1 18,mark 53 1 38,
   mark 54 1 24,mark 56 1 28,mark 59 1 58,mark 60 1 20]
private theorem part16to17 : Slice ChainPanel.latest 16 17 15 750 763 :=
  slices ChainPanel.latest (h:=1400) (ρ:=36) rows16to17 layer16to17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60]
    16 15 [260] [12,15,16] [750,752,754,756,757,758,760,762,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] (by decide +kernel) (by apply splitCells 45 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 756 [750,752,754,756] [757,758,760,762,763] (by apply splitCrowded 752 [750,752] [754,756] <;> decide +kernel) (by exact splitCrowded 758 [757,758] [760,762,763] (by decide +kernel) (by apply splitCrowded 760 [760] [762,763] <;> decide +kernel)))

theorem band16 : FiniteCuts19227.Band 16 16 750 763 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part16to16 part16to17

end JSP233.SpanWindow

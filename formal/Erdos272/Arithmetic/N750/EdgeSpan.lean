module

public import Erdos272.Certificates.N750.SpanBands

@[expose] public section
namespace JSP233.SpanWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows17to17 : List Row :=
  [mark 16 4 8,mark 17 4 16,mark 18 4 8,mark 19 4 10,
   mark 20 4 10,mark 21 3 9,mark 21 4 11,mark 22 3 8,
   mark 23 3 18,mark 24 3 12,mark 25 3 16,mark 26 3 12,
   mark 27 3 22,mark 28 2 2,mark 28 3 7,mark 29 2 30,
   mark 30 2 3,mark 35 1 3,mark 37 2 36,mark 38 2 17,
   mark 39 1 15,mark 39 2 6,mark 42 1 20,mark 43 1 22,
   mark 45 1 3,mark 47 1 40,mark 48 1 20,mark 49 1 30,
   mark 53 1 38,mark 54 1 24,mark 55 1 34,mark 56 1 28,
   mark 57 1 56,mark 58 1 16,mark 60 1 12,pin 225 5 242]
private def layer17to17 : List Row :=
  [mark 31 2 30,mark 32 2 16,mark 33 2 19,mark 34 2 15,
   mark 35 2 28,mark 36 2 6,mark 39 2 18,mark 40 1 12,
   mark 41 1 40,mark 44 1 22,mark 45 1 42,mark 46 1 16,
   mark 50 1 24,mark 51 1 50,mark 52 1 18,mark 59 1 58]
private theorem part17to17 : Slice ChainPanel.latest 17 17 12 750 763 :=
  slices ChainPanel.latest (h:=1390) (ρ:=36) rows17to17 layer17to17 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60]
    16 12 [409,793,1035,1104] [10,13,14,15,16,17] [750,751,752,754,756,757,758,760,762,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 30 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] (by decide +kernel) (by apply splitCells 45 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 756 [750,751,752,754,756] [757,758,760,762,763] (by exact splitCrowded 751 [750,751] [752,754,756] (by apply splitCrowded 750 [750] [751] <;> decide +kernel) (by exact splitCrowded 752 [752] [754,756] (by decide +kernel) (by apply splitCrowded 754 [754] [756] <;> decide +kernel))) (by exact splitCrowded 758 [757,758] [760,762,763] (by apply splitCrowded 757 [757] [758] <;> decide +kernel) (by exact splitCrowded 760 [760] [762,763] (by decide +kernel) (by apply splitCrowded 762 [762] [763] <;> decide +kernel))))

private def rows17to18 : List Row :=
  [mark 21 3 12,mark 21 4 1,mark 33 2 18,pin 225 5 214]
private def layer17to18 : List Row :=
  [mark 17 4 16,mark 18 4 8,mark 19 4 10,mark 20 4 10,
   mark 21 3 1,mark 21 4 7,mark 22 3 8,mark 23 3 18,
   mark 24 3 12,mark 25 3 16,mark 26 3 12,mark 27 3 22,
   mark 28 2 8,mark 28 3 1,mark 29 2 30,mark 30 1 1,
   mark 30 2 3,mark 31 2 30,mark 32 2 16,mark 33 2 1,
   mark 34 2 15,mark 35 1 4,mark 35 2 28,mark 36 2 6,
   mark 37 2 36,mark 38 1 2,mark 38 2 15,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 51 1 50,
   mark 52 1 18,mark 53 1 38,mark 54 1 24,mark 55 1 34,
   mark 56 1 28,mark 57 1 54]
private theorem part17to18 : Slice ChainPanel.latest 17 18 16 750 763 :=
  slices ChainPanel.latest (h:=1282) (ρ:=44) rows17to18 layer17to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    17 16 [50] [13,16,17] [750,752,754,756,758,760,762,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 44 [31,32,33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 756 [750,752,754,756] [758,760,762,763] (by apply splitCrowded 752 [750,752] [754,756] <;> decide +kernel) (by apply splitCrowded 760 [758,760] [762,763] <;> decide +kernel))

theorem band17 : FiniteCuts19227.Band 17 17 750 763 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part17to17 part17to18

end JSP233.SpanWindow

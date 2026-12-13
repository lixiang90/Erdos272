module

public import Erdos272.Certificates.N750.SpanBands

@[expose] public section
namespace JSP233.SpanWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows18to18 : List Row :=
  [mark 17 4 16,mark 18 4 8,mark 19 4 10,mark 20 4 10,
   mark 21 3 16,mark 21 4 4,mark 22 3 8,mark 23 3 18,
   mark 24 3 12,mark 25 3 16,mark 26 3 12,mark 27 2 8,
   mark 27 3 13,mark 29 2 30,mark 30 1 1,mark 34 2 7,
   mark 36 1 7,mark 38 1 16,mark 41 1 40,mark 43 1 22,
   mark 44 1 22,mark 47 1 30,mark 48 1 20,mark 49 1 30,
   mark 50 1 24,mark 51 1 50,mark 54 1 24,pin 225 5 198]
private def layer18to18 : List Row :=
  [mark 28 2 10,mark 30 2 3,mark 31 2 30,mark 32 2 16,
   mark 33 2 19,mark 34 2 9,mark 35 1 6,mark 35 2 28,
   mark 36 2 6,mark 37 2 27,mark 39 1 38,mark 40 1 12,
   mark 42 1 20,mark 45 1 44,mark 46 1 16,mark 47 1 11,
   mark 52 1 18,mark 53 1 38,mark 55 1 34,mark 56 1 18]
private theorem part18to18 : Slice ChainPanel.latest 18 18 13 750 763 :=
  slices ChainPanel.latest (h:=1202) (ρ:=44) rows18to18 layer18to18 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    17 13 [335,649,900,954] [10,13,14,15,16,17,18] [750,751,752,754,756,757,759,761,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] (by decide +kernel) (by apply splitCells 44 [31,32,33,34,35,36,37,38,39,40,41,42,43] [44,45,46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 754 [750,751,752,754] [756,757,759,761,763] (by exact splitCrowded 751 [750,751] [752,754] (by apply splitCrowded 750 [750] [751] <;> decide +kernel) (by apply splitCrowded 752 [752] [754] <;> decide +kernel)) (by exact splitCrowded 757 [756,757] [759,761,763] (by apply splitCrowded 756 [756] [757] <;> decide +kernel) (by exact splitCrowded 759 [759] [761,763] (by decide +kernel) (by apply splitCrowded 761 [761] [763] <;> decide +kernel))))

private def rows18to19 : List Row :=
  [mark 21 4 10,mark 27 3 13,mark 29 2 22,pin 225 5 173]
private def layer18to19 : List Row :=
  [mark 18 4 12,mark 19 4 10,mark 20 4 10,mark 21 3 6,
   mark 21 4 5,mark 22 3 8,mark 23 3 18,mark 24 3 12,
   mark 25 3 16,mark 26 3 12,mark 27 2 10,mark 27 3 2,
   mark 28 2 8,mark 29 2 6,mark 30 2 7,mark 31 2 27,
   mark 32 2 16,mark 33 2 22,mark 34 2 12,mark 35 1 3,
   mark 35 2 31,mark 36 1 12,mark 36 2 6,mark 37 1 12,
   mark 37 2 11,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 18,
   mark 53 1 38,mark 54 1 14]
private theorem part18to19 : Slice ChainPanel.latest 18 19 17 750 763 :=
  slices ChainPanel.latest (h:=1120) (ρ:=49) rows18to19 layer18to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54]
    18 17 [60] [13,16,17,18] [750,752,754,756,758,760,762,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54] (by decide +kernel) (by apply splitCells 43 [31,32,33,34,35,36,37,38,39,40,41,42] [43,44,45,46,47,48,49,50,51,52,53,54] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 756 [750,752,754,756] [758,760,762,763] (by apply splitCrowded 752 [750,752] [754,756] <;> decide +kernel) (by apply splitCrowded 760 [758,760] [762,763] <;> decide +kernel))

theorem band18 : FiniteCuts19227.Band 18 18 750 763 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part18to18 part18to19

end JSP233.SpanWindow

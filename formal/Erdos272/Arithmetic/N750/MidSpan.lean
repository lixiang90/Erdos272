module

public import Erdos272.Certificates.N750.SpanBands

@[expose] public section
namespace JSP233.SpanWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows19to19 : List Row :=
  [mark 18 4 13,mark 19 4 10,mark 20 4 10,mark 21 3 1,
   mark 21 4 13,mark 22 3 8,mark 23 3 18,mark 24 3 12,
   mark 25 3 16,mark 26 3 12,mark 27 3 11,mark 32 2 10,
   mark 36 1 12,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 44 1 22,mark 45 1 1,
   mark 46 1 16,mark 48 1 20,mark 49 1 30,pin 225 5 166]
private def layer19to19 : List Row :=
  [mark 21 3 6,mark 27 2 14,mark 28 2 8,mark 29 2 28,
   mark 30 2 7,mark 31 2 27,mark 32 2 7,mark 33 2 22,
   mark 34 2 12,mark 35 1 2,mark 35 2 31,mark 36 2 6,
   mark 37 1 21,mark 37 2 1,mark 43 1 22,mark 45 1 44,
   mark 47 1 40,mark 50 1 24,mark 51 1 50,mark 52 1 18,
   mark 53 1 27]
private theorem part19to19 : Slice ChainPanel.latest 19 19 14 750 763 :=
  slices ChainPanel.latest (h:=1088) (ρ:=49) rows19to19 layer19to19 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
    18 14 [287,551,806,866] [10,13,14,15,16,17,18,19] [750,751,752,753,754,755,756,757,758,759,760,762,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 31 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] (by decide +kernel) (by apply splitCells 42 [31,32,33,34,35,36,37,38,39,40,41] [42,43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by exact splitCrowded 755 [750,751,752,753,754,755] [756,757,758,759,760,762,763] (by exact splitCrowded 752 [750,751,752] [753,754,755] (by exact splitCrowded 750 [750] [751,752] (by decide +kernel) (by apply splitCrowded 751 [751] [752] <;> decide +kernel)) (by exact splitCrowded 753 [753] [754,755] (by decide +kernel) (by apply splitCrowded 754 [754] [755] <;> decide +kernel))) (by exact splitCrowded 758 [756,757,758] [759,760,762,763] (by exact splitCrowded 756 [756] [757,758] (by decide +kernel) (by apply splitCrowded 757 [757] [758] <;> decide +kernel)) (by exact splitCrowded 760 [759,760] [762,763] (by apply splitCrowded 759 [759] [760] <;> decide +kernel) (by apply splitCrowded 762 [762] [763] <;> decide +kernel))))

private def rows19to20 : List Row :=
  [mark 19 4 9,mark 22 3 4,mark 23 3 8,mark 32 2 13,
   pin 225 5 139]
private def layer19to20 : List Row :=
  [mark 19 4 1,mark 20 4 10,mark 21 4 19,mark 22 4 4,
   mark 23 3 11,mark 24 3 11,mark 25 3 17,mark 26 3 12,
   mark 27 2 8,mark 27 3 12,mark 28 2 10,mark 29 2 31,
   mark 30 1 2,mark 30 2 2,mark 31 2 30,mark 32 2 4,
   mark 33 2 19,mark 34 2 15,mark 35 1 19,mark 35 2 15,
   mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 49 1 30,mark 50 1 24,mark 51 1 24]
private theorem part19to20 : Slice ChainPanel.latest 19 20 18 750 763 :=
  slices ChainPanel.latest (h:=994) (ρ:=53) rows19to20 layer19to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
    19 18 [62] [14,17,18,19] [751,753,756,759,762,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 756 [751,753,756] [759,762,763] (by apply splitCrowded 751 [751] [753,756] <;> decide +kernel) (by apply splitCrowded 759 [759] [762,763] <;> decide +kernel))

theorem band19 : FiniteCuts19227.Band 19 19 750 763 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part19to19 part19to20

end JSP233.SpanWindow

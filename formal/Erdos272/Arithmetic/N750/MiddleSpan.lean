module

public import Erdos272.Certificates.N750.SpanBands

@[expose] public section
namespace JSP233.SpanWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows20to20 : List Row :=
  [mark 19 4 9,mark 20 4 10,mark 21 4 19,mark 22 3 5,
   mark 22 4 4,mark 23 3 18,mark 24 3 9,mark 25 3 17,
   mark 26 3 12,mark 27 3 11,mark 30 2 2,mark 31 2 21,
   mark 32 2 16,mark 33 2 19,mark 34 2 15,mark 35 2 14,
   mark 36 1 18,mark 40 1 12,mark 42 1 20,mark 44 1 6,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 50 1 24,
   pin 225 5 138]
private def layer20to20 : List Row :=
  [mark 24 3 3,mark 27 2 9,mark 28 2 10,mark 29 2 31,
   mark 30 1 2,mark 31 2 9,mark 35 1 21,mark 37 1 22,
   mark 38 1 16,mark 39 1 38,mark 41 1 40,mark 43 1 22,
   mark 44 1 16,mark 48 1 20,mark 49 1 30,mark 51 1 19]
private theorem part20to20 : Slice ChainPanel.latest 20 20 15 750 763 :=
  slices ChainPanel.latest (h:=988) (ρ:=53) rows20to20 layer20to20 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
    18 15 [241,385,668,783] [10,13,15,16,17,18,19,20] [750,751,752,753,754,756,757,759,761,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 754 [750,751,752,753,754] [756,757,759,761,763] (by exact splitCrowded 751 [750,751] [752,753,754] (by apply splitCrowded 750 [750] [751] <;> decide +kernel) (by exact splitCrowded 752 [752] [753,754] (by decide +kernel) (by apply splitCrowded 753 [753] [754] <;> decide +kernel))) (by exact splitCrowded 757 [756,757] [759,761,763] (by apply splitCrowded 756 [756] [757] <;> decide +kernel) (by exact splitCrowded 759 [759] [761,763] (by decide +kernel) (by apply splitCrowded 761 [761] [763] <;> decide +kernel))))

private def rows20to21 : List Row :=
  [mark 20 5 4,mark 22 4 7,mark 23 3 6,mark 23 4 3,
   mark 33 2 22,mark 34 2 9,mark 35 2 2,pin 225 5 109]
private def layer20to21 : List Row :=
  [mark 20 4 5,mark 21 4 20,mark 22 4 1,mark 23 3 10,
   mark 24 3 12,mark 25 3 16,mark 26 3 12,mark 27 2 24,
   mark 27 3 1,mark 28 2 8,mark 29 2 28,mark 30 2 9,
   mark 31 2 25,mark 32 2 16,mark 34 2 3,mark 35 1 33,
   mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 42 1 20,mark 43 1 22,
   mark 44 1 22,mark 45 1 44,mark 46 1 16,mark 47 1 40,
   mark 48 1 20,mark 49 1 1]
private theorem part20to21 : Slice ChainPanel.latest 20 21 19 750 763 :=
  slices ChainPanel.latest (h:=896) (ρ:=62) rows20to21 layer20to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]
    20 19 [72] [14,18,19,20] [753,757,762,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 31 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] <;> decide +kernel) (by decide +kernel)
    (by decide) (by apply splitCrowded 757 [753,757] [762,763] <;> decide +kernel)

theorem band20 : FiniteCuts19227.Band 20 20 750 763 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part20to20 part20to21

end JSP233.SpanWindow

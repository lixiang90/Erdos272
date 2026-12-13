module

public import Erdos272.Certificates.N750.SpanBands

@[expose] public section
namespace JSP233.SpanWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows21to21 : List Row :=
  [mark 20 4 6,mark 20 5 3,mark 21 4 20,mark 22 4 8,
   mark 23 3 6,mark 23 4 3,mark 36 1 18,mark 38 1 16,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 47 1 40,mark 48 1 20,pin 225 5 110]
private def layer21to21 : List Row :=
  [mark 23 3 9,mark 24 3 12,mark 25 3 16,mark 26 3 12,
   mark 27 2 24,mark 27 3 2,mark 28 2 8,mark 29 2 28,
   mark 30 2 9,mark 31 2 25,mark 32 2 16,mark 33 2 22,
   mark 34 2 12,mark 35 1 31,mark 35 2 3,mark 36 1 1,
   mark 37 1 22,mark 39 1 38,mark 40 1 12,mark 45 1 44,
   mark 46 1 16,mark 49 1 4]
private theorem part21to21 : Slice ChainPanel.latest 21 21 16 750 763 :=
  slices ChainPanel.latest (h:=900) (ρ:=62) rows21to21 layer21to21 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]
    20 16 [270,446,615,709] [10,13,14,16,17,18,21] [750,752,754,756,758,760,762,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 31 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] <;> decide +kernel) (by decide +kernel)
    (by decide) (by exact splitCrowded 756 [750,752,754,756] [758,760,762,763] (by exact splitCrowded 752 [750,752] [754,756] (by apply splitCrowded 750 [750] [752] <;> decide +kernel) (by apply splitCrowded 754 [754] [756] <;> decide +kernel)) (by exact splitCrowded 760 [758,760] [762,763] (by apply splitCrowded 758 [758] [760] <;> decide +kernel) (by apply splitCrowded 762 [762] [763] <;> decide +kernel)))

private def rows21to22 : List Row :=
  [mark 21 5 6,mark 22 4 1,mark 23 4 2,mark 25 3 6,
   mark 26 3 12,mark 27 3 6,mark 32 2 8,mark 33 2 14,
   pin 225 5 81]
private def layer21to22 : List Row :=
  [mark 21 4 10,mark 22 4 9,mark 23 3 18,mark 24 3 9,
   mark 25 3 13,mark 27 2 12,mark 28 2 10,mark 29 2 33,
   mark 30 1 4,mark 31 2 30,mark 32 2 8,mark 33 1 9,
   mark 34 1 12,mark 35 1 34,mark 36 1 18,mark 37 1 22,
   mark 38 1 16,mark 39 1 38,mark 40 1 12,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 6]
private theorem part21to22 : Slice ChainPanel.latest 21 22 20 750 763 :=
  slices ChainPanel.latest (h:=806) (ρ:=71) rows21to22 layer21to22 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46]
    21 20 [82] [16,21] [754,759,763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 30 [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band21 : FiniteCuts19227.Band 21 21 750 763 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part21to21 part21to22

end JSP233.SpanWindow

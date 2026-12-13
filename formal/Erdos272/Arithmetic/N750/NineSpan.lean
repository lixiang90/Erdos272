module

public import Erdos272.Certificates.N750.SpanBands

@[expose] public section
namespace JSP233.SpanWindow
open RowWindow (Row)
open RowWindow.Row
open BalancePoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows9to9 : List Row :=
  [mark 8 1 4,mark 9 1 8,mark 10 1 4,mark 11 1 10,
   mark 12 1 6,mark 13 1 6,mark 14 1 8,mark 15 1 14,
   mark 16 1 6,mark 17 1 16,mark 18 1 8,mark 19 1 10,
   mark 20 1 10,mark 21 1 20,mark 22 1 8,mark 23 1 18,
   mark 24 1 12,mark 25 1 16,mark 26 1 12,mark 27 1 26,
   mark 28 1 8,mark 29 1 28,mark 30 1 16,mark 31 1 18,
   mark 32 1 16,mark 33 1 22,mark 34 1 12,mark 35 1 34,
   mark 36 1 18,mark 37 1 22,mark 38 1 16,mark 39 1 38,
   mark 40 1 12,mark 41 1 40,mark 62 1 475,pin 225 5 999]
private def layer9to9 : List Row :=
  []
private theorem part9to9 : Slice ChainPanel.latest 9 9 5 750 763 :=
  slices ChainPanel.latest (h:=2020) (ρ:=6) rows9to9 layer9to9 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,62]
    9 5 [1007,1011,1015] [9] [763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 24 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,62] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows9to10 : List Row :=
  [mark 9 2 8,mark 10 2 4,mark 11 2 10,mark 12 2 4,
   mark 13 2 8,mark 14 2 8,mark 15 1 2,mark 15 2 8,
   mark 16 2 8,mark 17 2 18,mark 18 1 5,mark 18 2 3,
   mark 19 1 3,mark 19 2 7,mark 20 1 10,mark 21 1 20,
   mark 22 1 8,mark 23 1 18,mark 24 1 12,mark 25 1 16,
   mark 26 1 12,mark 27 1 26,mark 28 1 8,mark 29 1 28,
   mark 30 1 16,mark 31 1 18,mark 32 1 16,mark 33 1 22,
   mark 34 1 12,mark 35 1 34,mark 53 1 490,mark 54 1 24,
   mark 55 1 34,mark 56 1 28,mark 57 1 56,mark 58 1 16,
   mark 59 1 58,mark 60 1 13,pin 225 5 908]
private def layer9to10 : List Row :=
  []
private theorem part9to10 : Slice ChainPanel.latest 9 10 8 750 763 :=
  slices ChainPanel.latest (h:=2021) (ρ:=0) rows9to10 layer9to10 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,53,54,55,56,57,58,59,60]
    10 8 [1009] [9] [763]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 25 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] [25,26,27,28,29,30,31,32,33,34,35,53,54,55,56,57,58,59,60] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band9 : FiniteCuts19227.Band 9 9 750 763 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part9to9 part9to10

end JSP233.SpanWindow

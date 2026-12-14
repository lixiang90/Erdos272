module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows26to26 : List Row :=
  [mark 25 4 3,mark 25 5 13,mark 26 4 12,mark 27 3 11,
   mark 27 4 15,mark 28 3 8,mark 29 3 28,mark 30 3 7,
   mark 31 2 21,mark 31 3 6,mark 32 2 16,mark 33 2 22,
   mark 34 2 12,mark 35 1 3,mark 35 2 31,mark 36 1 12,
   mark 36 2 6,mark 37 1 19,mark 37 2 3,mark 38 1 16,
   mark 39 1 38,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 48 1 20,mark 49 1 29,pin 225 5 30]
private def layer26to26 : List Row :=
  []
private theorem part26to26 : Slice ChainPanel.latest 26 26 21 736 749 :=
  slices ChainPanel.latest (h:=820) (ρ:=37) rows26to26 layer26to26 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]
    25 21 [402,531,599,649] [18,26] [740,745,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 32 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows26to27 : List Row :=
  [mark 26 5 1,mark 28 4 5,mark 33 2 22,mark 37 2 2,
   mark 38 1 16,mark 39 1 27,pin 225 5 24]
private def layer26to27 : List Row :=
  [mark 25 5 2,mark 26 4 1,mark 26 5 10,mark 27 4 26,
   mark 28 3 2,mark 28 4 1,mark 29 3 28,mark 30 3 16,
   mark 31 2 13,mark 31 3 5,mark 32 2 16,mark 34 2 12,
   mark 35 2 34,mark 36 1 5,mark 36 2 12,mark 37 2 20,
   mark 39 1 12,mark 40 1 12,mark 41 1 40,mark 42 1 20,
   mark 43 1 22,mark 44 1 22,mark 45 1 44,mark 46 1 16,
   mark 47 1 40,mark 48 1 20,mark 49 1 30,mark 50 1 24,
   mark 51 1 42]
private theorem part26to27 : Slice ChainPanel.latest 26 27 25 736 749 :=
  slices ChainPanel.latest (h:=844) (ρ:=0) rows26to27 layer26to27 [16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
    26 25 [59] [26] [749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 34 [16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band26 : FiniteCuts19227.Band 26 26 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part26to26 part26to27

end JSP233.TwoMarksWindow

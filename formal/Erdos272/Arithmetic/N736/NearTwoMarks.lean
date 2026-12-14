module

public import Erdos272.Certificates.N736.TwoMarksBands

@[expose] public section
namespace JSP233.TwoMarksWindow
open RowWindow (Row)
open RowWindow.Row
open TwoMarksPoint (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows28to28 : List Row :=
  [mark 26 4 5,mark 27 3 12,mark 27 4 12,mark 28 3 10,
   mark 29 3 28,mark 30 3 5,mark 31 2 19,mark 31 3 11,
   mark 32 2 16,mark 33 2 20,mark 34 2 14,mark 35 1 4,
   mark 35 2 29,mark 36 1 12,mark 36 2 6,mark 37 1 6,
   mark 37 2 17,mark 38 1 16,mark 39 1 38,mark 40 1 12,
   mark 41 1 40,mark 42 1 20,mark 43 1 22,mark 44 1 22,
   mark 45 1 44,mark 46 1 16,mark 47 1 40,mark 48 1 20,
   mark 49 1 30,mark 50 1 24,mark 51 1 37,pin 225 5 28]
private def layer28to28 : List Row :=
  []
private theorem part28to28 : Slice ChainPanel.latest 28 28 23 736 749 :=
  slices ChainPanel.latest (h:=843) (ρ:=0) rows28to28 layer28to28 [17,20,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
    27 23 [409,546,624,659] [28] [740,746,749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 36 [17,20,22,23,24,25,26,27,28,29,30,31,32,33,34,35] [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows28to29 : List Row :=
  [mark 29 4 10,mark 39 2 11,mark 40 2 5,mark 48 1 9,
   mark 49 1 30,mark 50 1 24,mark 51 1 50,mark 52 1 18,
   mark 53 1 38,mark 54 1 24,mark 55 1 34,mark 56 1 4,
   pin 225 5 25]
private def layer28to29 : List Row :=
  [mark 27 4 1,mark 27 5 17,mark 28 4 10,mark 29 3 14,
   mark 29 4 10,mark 30 1 3,mark 31 3 30,mark 32 3 16,
   mark 33 2 16,mark 33 3 3,mark 34 2 15,mark 35 1 3,
   mark 35 2 28,mark 36 2 6,mark 37 2 36,mark 38 2 17,
   mark 39 1 12,mark 39 2 15,mark 40 1 7,mark 41 1 40,
   mark 42 1 20,mark 43 1 22,mark 44 1 22,mark 45 1 44,
   mark 46 1 16,mark 47 1 40,mark 48 1 12]
private theorem part28to29 : Slice ChainPanel.latest 28 29 27 736 749 :=
  slices ChainPanel.latest (h:=971) (ρ:=0) rows28to29 layer28to29 [17,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
    28 27 [231] [28] [749]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 38 [17,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37] [38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band28 : FiniteCuts19227.Band 28 28 736 749 :=
  combine ChainPanel.latest (by decide) (by decide) (by decide) part28to28 part28to29

end JSP233.TwoMarksWindow

module

public import Erdos272.Certificates.N950.MarginBands

@[expose] public section
namespace JSP233.MarginWindow
open RowWindow (Row)
open RowWindow.Row
open FusionWindow (splitCells)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private def rows27to27 : List Row :=
  [mark 41 1 37,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 51 1 32,mark 52 1 22,
   mark 53 1 60,mark 54 1 9,mark 55 1 42,mark 56 1 20,
   mark 57 1 32,mark 33 2 12,mark 34 2 15,mark 35 2 28,
   mark 36 2 6,mark 37 2 36,mark 38 2 17,mark 39 2 26,
   mark 40 2 12,mark 41 2 11,mark 29 3 6,mark 31 3 30,
   mark 32 3 16,mark 33 3 7,mark 26 4 7,mark 27 4 19,
   mark 28 4 10,mark 29 4 5,mark 29 5 23,mark 26 6 4,
   pin 225 6 42]
private def layer27to27 : List Row :=
  []
private theorem part27to27 : Slice 27 27 22 950 999 :=
  slices (h:=1001) rows27to27 layer27to27 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]
    26 22 [499,666,750,800] [27] [955,961,968,975,982,990,998,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by exact splitCells 37 [16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36] [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] (by decide +kernel) (by apply splitCells 47 [37,38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56,57] <;> decide +kernel)) (by decide +kernel)
    (by decide) (by decide +kernel)

private def rows27to28 : List Row :=
  [mark 51 1 32,mark 55 1 42,mark 57 1 17,mark 39 2 1,
   mark 40 2 12,mark 41 2 17,mark 31 3 14,mark 32 3 16,
   mark 27 5 11,mark 27 6 6,mark 26 7 1,pin 225 6 25]
private def layer27to28 : List Row :=
  [mark 41 1 31,mark 42 1 1,mark 43 1 43,mark 44 1 18,
   mark 45 1 21,mark 46 1 21,mark 47 1 53,mark 48 1 8,
   mark 49 1 46,mark 50 1 15,mark 52 1 22,mark 53 1 60,
   mark 54 1 9,mark 56 1 20,mark 57 1 19,mark 58 1 13,
   mark 34 2 5,mark 35 2 28,mark 36 2 6,mark 37 2 36,
   mark 38 2 17,mark 39 2 25,mark 29 3 4,mark 31 3 17,
   mark 33 3 19,mark 34 3 10,mark 28 4 10,mark 29 4 15,
   mark 29 5 14,mark 26 6 1,mark 27 6 3]
private theorem part27to28 : Slice 27 28 26 950 999 :=
  slices (h:=1000) rows27to28 layer27to28 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
    27 26 [100] [27] [980,999]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by apply splitCells 38 [17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37] [38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] <;> decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)

theorem band27 : FiniteCuts19227.Band 27 27 950 999 :=
  combine (by decide) (by decide) (by decide) part27to27 part27to28

end JSP233.MarginWindow
